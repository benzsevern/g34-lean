module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

/-! # Diagonal cone coefficient: the variables of a polynomial ring

The variables `X₀, …, X_{n-1}` of `S[X₀, …, X_{n-1}]` are a weakly regular sequence, and they
generate the kernel of the constant coefficient. The induction peels off `X₀` through
`S[X₀, …, X_n] ≅ S[X₁, …, X_n][X₀]` and `P[X] ⧸ (X) ≅ P`.
-/

noncomputable section
namespace HodgeLean.Adapters
open MvPolynomial Pointwise

universe u

section poly
variable {P : Type u} [CommRing P]

/-- The variable of a polynomial ring followed by constants weakly regular on the coefficient ring
is weakly regular.
Source: Mathlib, `Polynomial.isRegular_X` and `RingTheory.Sequence.isWeaklyRegular_cons_iff`. -/
theorem a3b3_polynomial_X_cons_isWeaklyRegular (rs : List P)
    (h : RingTheory.Sequence.IsWeaklyRegular P rs) :
    RingTheory.Sequence.IsWeaklyRegular (Polynomial P) (Polynomial.X :: rs.map Polynomial.C) := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
  refine ⟨fun a b hab => Polynomial.isRegular_X.1 hab, ?_⟩
  set N : Submodule (Polynomial P) (Polynomial P) := (Polynomial.X : Polynomial P) • ⊤
  have hker : N.restrictScalars P = LinearMap.ker (Polynomial.lcoeff P 0) := by
    ext g
    rw [Submodule.restrictScalars_mem, LinearMap.mem_ker, Polynomial.lcoeff_apply,
      ← Polynomial.X_dvd_iff, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨c, -, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, Submodule.mem_top, rfl⟩
  have hf : Function.Surjective (Polynomial.lcoeff P 0) := fun a =>
    ⟨Polynomial.C a, Polynomial.coeff_C_zero⟩
  let e : QuotSMulTop (Polynomial.X : Polynomial P) (Polynomial P) ≃ₗ[P] P :=
    (Submodule.Quotient.restrictScalarsEquiv P N).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans
        ((Polynomial.lcoeff P 0).quotKerEquivOfSurjective hf))
  refine (e.toAddEquiv.isWeaklyRegular_congr ?_).2 h
  refine List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun a _ x => ?_)
  change e (Polynomial.C a • x) = a • e x
  rw [← e.map_smul]
  congr 1
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    Polynomial.C_mul']

end poly

section mv
variable (S : Type u) [CommRing S]

/-- The variables of a polynomial ring in finitely many variables are a weakly regular sequence.
Source: Matsumura, *Commutative Ring Theory*, §16 (the variables of a polynomial ring);
Mathlib, `MvPolynomial.finSuccEquiv`. -/
theorem a3b3_mvPolynomial_X_isWeaklyRegular : ∀ n : ℕ,
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) S)
      (List.ofFn fun i : Fin n => (X i : MvPolynomial (Fin n) S))
  | 0 => by
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsWeaklyRegular.nil _ _
  | n + 1 => by
    have ih := a3b3_mvPolynomial_X_isWeaklyRegular n
    let σ := (finSuccEquiv S n).toRingEquiv
    have := RingHomInvPair.of_ringEquiv σ
    have := RingHomInvPair.of_ringEquiv_symm σ
    let e := σ.toSemilinearEquiv
    rw [e.isWeaklyRegular_congr', List.ofFn_succ, List.map_cons, List.map_ofFn]
    have h0 : (σ : MvPolynomial (Fin (n + 1)) S →+* Polynomial (MvPolynomial (Fin n) S)) (X 0) =
        Polynomial.X := finSuccEquiv_X_zero (R := S) (n := n)
    have hs : ((σ : MvPolynomial (Fin (n + 1)) S →+* Polynomial (MvPolynomial (Fin n) S)) ∘ fun i : Fin n => (X i.succ : MvPolynomial (Fin (n + 1)) S)) =
        fun i => Polynomial.C (X i) := funext fun i => finSuccEquiv_X_succ (R := S) (n := n)
    rw [h0, hs]
    have := a3b3_polynomial_X_cons_isWeaklyRegular _ ih
    rwa [List.map_ofFn] at this

/-- The variables generate the kernel of the constant coefficient.
Source: Mathlib, `MvPolynomial.mem_ideal_span_X_image`. -/
theorem a3b3_mvPolynomial_ker_constantCoeff (n : ℕ) :
    RingHom.ker (constantCoeff : MvPolynomial (Fin n) S →+* S) =
      Ideal.ofList (List.ofFn fun i : Fin n => (X i : MvPolynomial (Fin n) S)) := by
  have hset : {r | r ∈ List.ofFn fun i : Fin n => (X i : MvPolynomial (Fin n) S)} =
      X '' (Set.univ : Set (Fin n)) := by
    ext r
    simp [List.mem_ofFn]
  rw [Ideal.ofList, hset]
  ext f
  rw [RingHom.mem_ker, mem_ideal_span_X_image]
  constructor
  · intro hf m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq] at hm
      exact hm hf
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm0
    exact ⟨i, Set.mem_univ _, hi⟩
  · intro hf
    rw [MvPolynomial.constantCoeff_eq]
    by_contra h
    obtain ⟨i, -, hi⟩ := hf 0 (MvPolynomial.mem_support_iff.2 h)
    exact hi rfl

end mv

end HodgeLean.Adapters
