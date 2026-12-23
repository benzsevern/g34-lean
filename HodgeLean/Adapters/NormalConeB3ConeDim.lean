module

public import HodgeLean.Adapters.NormalConeB3DimAlg
public import HodgeLean.Adapters.NormalCone
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section

/-! # Diagonal cone coefficient: the dimension of the components of a normal cone

For a finitely generated algebra `A` over a field and an ideal `J`, every irreducible component of
`Spec gr_J A` has the dimension of some irreducible component of `Spec A` (Fulton, Appendix B.6.6).
The proof runs through the extended Rees algebra `D = A[J t⁻¹, t]`: a minimal prime `Q` over `t`
contains a minimal prime `P` of `D`, which is the set of Laurent polynomials with coefficients in a
minimal prime `p` of `A`; Krull's principal ideal theorem and the dimension formula give
`dim D/Q = dim D/P - 1 = dim A/p`.
-/

noncomputable section
namespace HodgeLean.Adapters
open Ideal LaurentPolynomial

universe u

/-- Over a field, an algebraic extension of finitely generated domains preserves the dimension.
Source: Matsumura, *Commutative Ring Theory*, Theorem 5.6; Mathlib, `trdeg_add_eq`. -/
theorem a3b3_ringKrullDim_eq_of_isAlgebraic {k B B' : Type u} [Field k] [CommRing B] [IsDomain B]
    [CommRing B'] [IsDomain B'] [Algebra k B] [Algebra k B'] [Algebra B B']
    [IsScalarTower k B B'] [Algebra.FiniteType k B] [Algebra.FiniteType k B']
    [FaithfulSMul B B'] [Algebra.IsAlgebraic B B'] : ringKrullDim B' = ringKrullDim B := by
  obtain ⟨n, hn, hnt⟩ := a3b3_exists_ringKrullDim_eq_trdeg (k := k) (A := B)
  obtain ⟨m, hm, hmt⟩ := a3b3_exists_ringKrullDim_eq_trdeg (k := k) (A := B')
  have : FaithfulSMul k B := (faithfulSMul_iff_algebraMap_injective k B).2
    (algebraMap k B).injective
  have h := trdeg_add_eq k B (A := B')
  rw [trdeg_eq_zero (R := B) (A := B'), add_zero, hnt, hmt] at h
  have : n = m := by exact_mod_cast h
  rw [hn, hm, this]

section rees
variable {A : Type u} [CommRing A] (J : Ideal A)

/-- Reduction of the coefficients of a Laurent polynomial modulo an ideal.
Source: Mathlib, `AddMonoidAlgebra.mapRingHom`. -/
abbrev a3b3_laurentRed (p : Ideal A) : LaurentPolynomial A →+* LaurentPolynomial (A ⧸ p) :=
  AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk p)

theorem a3b3_laurentRed_C (p : Ideal A) (a : A) :
    a3b3_laurentRed p (C a) = C (Ideal.Quotient.mk p a) := by
  rw [← single_eq_C, AddMonoidAlgebra.mapRingHom_single, single_eq_C]

theorem a3b3_laurentRed_T (p : Ideal A) (n : ℤ) : a3b3_laurentRed p (T n) = T n := by
  rw [T, AddMonoidAlgebra.mapRingHom_single, map_one]
  rfl

/-- Reduction commutes with the inclusion of polynomials.
Source: Mathlib, `Polynomial.ringHom_ext`. -/
theorem a3b3_laurentRed_toLaurent (p : Ideal A) (f : Polynomial A) :
    a3b3_laurentRed p (Polynomial.toLaurent f) =
      Polynomial.toLaurent (f.map (Ideal.Quotient.mk p)) := by
  have : (a3b3_laurentRed p).comp Polynomial.toLaurent =
      Polynomial.toLaurent.comp (Polynomial.mapRingHom (Ideal.Quotient.mk p)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [Polynomial.toLaurent_C, a3b3_laurentRed_C]
    · simp [Polynomial.toLaurent_X, a3b3_laurentRed_T]
  exact RingHom.congr_fun this f

/-- The Laurent polynomials of the extended Rees algebra whose coefficients lie in `p`.
Source: Fulton, *Intersection Theory*, second edition, Appendix B.6.6. -/
def a3b3_coeffIdeal (p : Ideal A) : Ideal (a3cc3_deformationAlgebra J) :=
  RingHom.ker ((a3b3_laurentRed p).comp (a3cc3_deformationAlgebra J).val.toRingHom)

theorem a3b3_coeffIdeal_isPrime (p : Ideal A) [p.IsPrime] : (a3b3_coeffIdeal J p).IsPrime :=
  RingHom.ker_isPrime _

/-- The inclusion of polynomials in the parameter.
Source: Mathlib, `Polynomial.aeval`. -/
theorem a3b3_val_aeval_parameter (f : Polynomial A) :
    ((Polynomial.aeval (a3cc3_parameter J) f : a3cc3_deformationAlgebra J) : LaurentPolynomial A) =
      Polynomial.toLaurent f := by
  have : (a3cc3_deformationAlgebra J).val.comp (Polynomial.aeval (a3cc3_parameter J)) =
      Polynomial.toLaurentAlg := by
    apply Polynomial.algHom_ext
    simp [a3cc3_parameter, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X]
  exact congrArg (fun φ : Polynomial A →ₐ[A] LaurentPolynomial A => φ f) this

theorem a3b3_coeffIdeal_comap (p : Ideal A) :
    (a3b3_coeffIdeal J p).comap (algebraMap A (a3cc3_deformationAlgebra J)) = p := by
  ext a
  simp only [Ideal.mem_comap, a3b3_coeffIdeal, RingHom.mem_ker, RingHom.comp_apply]
  change a3b3_laurentRed p (C a) = 0 ↔ a ∈ p
  rw [a3b3_laurentRed_C, ← single_eq_C, AddMonoidAlgebra.single_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem]

end rees

section core
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (J : Ideal A)

theorem a3b3_mem_coeffIdeal (p : Ideal A) (g : a3cc3_deformationAlgebra J) :
    g ∈ a3b3_coeffIdeal J p ↔ ∀ n, (g : LaurentPolynomial A).coeff n ∈ p := by
  simp only [a3b3_coeffIdeal, RingHom.mem_ker, RingHom.comp_apply]
  constructor
  · intro h n
    have := congrArg (fun f : LaurentPolynomial (A ⧸ p) => f.coeff n) h
    simpa [a3b3_laurentRed, Ideal.Quotient.eq_zero_iff_mem] using this
  · intro h
    ext n
    simpa [a3b3_laurentRed, Ideal.Quotient.eq_zero_iff_mem] using h n

theorem a3b3_coeffIdeal_mono {p q : Ideal A} (h : q ≤ p) :
    a3b3_coeffIdeal J q ≤ a3b3_coeffIdeal J p := fun g hg =>
  (a3b3_mem_coeffIdeal J p g).2 fun n => h ((a3b3_mem_coeffIdeal J q g).1 hg n)

/-- Clearing denominators by a power of the parameter.
Source: Mathlib, `LaurentPolynomial.exists_T_pow`. -/
theorem a3b3_parameter_pow_mul (g : a3cc3_deformationAlgebra J) :
    ∃ (n : ℕ) (f : Polynomial A), a3cc3_parameter J ^ n * g = Polynomial.aeval (a3cc3_parameter J) f ∧
      Polynomial.toLaurent f = (g : LaurentPolynomial A) * T n := by
  obtain ⟨n, f, hf⟩ := (g : LaurentPolynomial A).exists_T_pow
  refine ⟨n, f, Subtype.ext ?_, hf⟩
  rw [a3b3_val_aeval_parameter, hf]
  change (T 1) ^ n * (g : LaurentPolynomial A) = _
  rw [T_pow, mul_comm]
  simp

include k in
/-- Every minimal prime over the parameter in the extended Rees algebra of a finitely generated
algebra over a field cuts out a quotient of the dimension of some irreducible component of
`Spec A`.
Source: Fulton, *Intersection Theory*, second edition, Appendix B.6.6 and §5.1; Krull's principal
ideal theorem (Mathlib, `Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes`) and the
dimension formula `a3b3_height_add_ringKrullDim_quotient`. -/
theorem a3b3_rees_minimalPrime_dim (Q : Ideal (a3cc3_deformationAlgebra J))
    (hQ : Q ∈ (Ideal.span {a3cc3_parameter J}).minimalPrimes) :
    ∃ p ∈ minimalPrimes A,
      ringKrullDim (a3cc3_deformationAlgebra J ⧸ Q) = ringKrullDim (A ⧸ p) := by
  have hA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hDft : Algebra.FiniteType A (a3cc3_deformationAlgebra J) :=
    a3cc3_deformationAlgebra_finiteType J
  have hDN : IsNoetherianRing (a3cc3_deformationAlgebra J) :=
    Algebra.FiniteType.isNoetherianRing A _
  have hQp : Q.IsPrime := hQ.1.1
  obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Q)
  have hPp : P.IsPrime := hPmin.1.1
  set t := a3cc3_parameter J
  have ht : t ∈ nonZeroDivisors (a3cc3_deformationAlgebra J) := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · apply a3cc3_parameter_mul_injective J
      simpa using hx
    · apply a3cc3_parameter_mul_injective J
      simp only [mul_zero]
      rw [mul_comm]
      exact hx
  have htP : t ∉ P := fun h =>
    Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hPmin) h ht
  set p := P.comap (algebraMap A (a3cc3_deformationAlgebra J))
  have hpp : p.IsPrime := Ideal.comap_isPrime _ _
  -- the minimal prime consists of the Laurent polynomials with coefficients in `p`
  have hcoef_le : ∀ q : Ideal A, q ≤ p → a3b3_coeffIdeal J q ≤ P := by
    intro q hq g hg
    obtain ⟨n, f, h1, hf⟩ := a3b3_parameter_pow_mul J g
    have hred : f.map (Ideal.Quotient.mk q) = 0 := by
      apply Polynomial.toLaurent_injective
      rw [← a3b3_laurentRed_toLaurent, hf, map_mul, map_zero]
      have : a3b3_laurentRed q (g : LaurentPolynomial A) = 0 := hg
      rw [this, zero_mul]
    have hfc : ∀ i, f.coeff i ∈ p := fun i => by
      have := congrArg (fun F : Polynomial (A ⧸ q) => F.coeff i) hred
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero,
        Ideal.Quotient.eq_zero_iff_mem] at this
      exact hq this
    have h2 : Polynomial.aeval t f ∈ P := by
      rw [Polynomial.aeval_eq_sum_range]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (hfc i)
    rw [← h1] at h2
    exact (hPp.mem_or_mem h2).resolve_left fun h => htP (hPp.mem_of_pow_mem _ h)
  have hPeq : a3b3_coeffIdeal J p = P := by
    have : (a3b3_coeffIdeal J p).IsPrime := a3b3_coeffIdeal_isPrime J p
    exact le_antisymm (hcoef_le p le_rfl) (hPmin.2 ⟨this, bot_le⟩ (hcoef_le p le_rfl))
  have hpmin : p ∈ minimalPrimes A := by
    refine ⟨⟨hpp, bot_le⟩, fun q ⟨hq, _⟩ hqp => ?_⟩
    have : (a3b3_coeffIdeal J q).IsPrime := a3b3_coeffIdeal_isPrime J q
    have h1 : a3b3_coeffIdeal J q = P :=
      le_antisymm (hcoef_le q hqp) (hPmin.2 ⟨this, bot_le⟩ (hcoef_le q hqp))
    have h2 := a3b3_coeffIdeal_comap J q
    rw [h1] at h2
    exact h2.le
  refine ⟨p, hpmin, ?_⟩
  -- the domain `(a3cc3_deformationAlgebra J ⧸ P) = (a3cc3_deformationAlgebra J)/P` contains `(A/p)[X]`, over which it is algebraic
  have hlift : ∀ a ∈ p, ((Ideal.Quotient.mk P).comp (algebraMap A (a3cc3_deformationAlgebra J))) a = 0 := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 ha
  let ψ : Polynomial (A ⧸ p) →+* (a3cc3_deformationAlgebra J ⧸ P) := Polynomial.eval₂RingHom
    (Ideal.Quotient.lift p ((Ideal.Quotient.mk P).comp (algebraMap A (a3cc3_deformationAlgebra J))) hlift)
    (Ideal.Quotient.mk P t)
  have hψ : ∀ f : Polynomial A,
      ψ (f.map (Ideal.Quotient.mk p)) = Ideal.Quotient.mk P (Polynomial.aeval t f) := by
    intro f
    have : ψ.comp (Polynomial.mapRingHom (Ideal.Quotient.mk p)) =
        (Ideal.Quotient.mk P).comp (Polynomial.aeval t).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a
        simp [ψ]
      · simp [ψ]
    exact RingHom.congr_fun this f
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    obtain ⟨f, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective F
    rw [hψ, Ideal.Quotient.eq_zero_iff_mem, ← hPeq] at hF
    have h1 : a3b3_laurentRed p (Polynomial.toLaurent f) = 0 := by
      rw [← a3b3_val_aeval_parameter]
      exact hF
    rw [a3b3_laurentRed_toLaurent] at h1
    exact Polynomial.toLaurent_injective (h1.trans (map_zero _).symm)
  let : Algebra (Polynomial (A ⧸ p)) (a3cc3_deformationAlgebra J ⧸ P) := ψ.toAlgebra
  have : IsScalarTower k (Polynomial (A ⧸ p)) (a3cc3_deformationAlgebra J ⧸ P) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change Ideal.Quotient.mk P (algebraMap k (a3cc3_deformationAlgebra J) c) =
        ψ (Polynomial.C (algebraMap k (A ⧸ p) c))
      simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rfl
  have : FaithfulSMul (Polynomial (A ⧸ p)) (a3cc3_deformationAlgebra J ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hψinj
  have : IsScalarTower A (Polynomial (A ⧸ p)) (a3cc3_deformationAlgebra J ⧸ P) := IsScalarTower.of_algebraMap_eq fun a => by
    change Ideal.Quotient.mk P (algebraMap A (a3cc3_deformationAlgebra J) a) = ψ (Polynomial.C (Ideal.Quotient.mk p a))
    simp [ψ]
  have : Algebra.FiniteType A (a3cc3_deformationAlgebra J ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ A P) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType (Polynomial (A ⧸ p)) (a3cc3_deformationAlgebra J ⧸ P) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A _ (a3cc3_deformationAlgebra J ⧸ P)
  have : Algebra.FiniteType k (A ⧸ p) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k p) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType k (Polynomial (A ⧸ p)) :=
    Algebra.FiniteType.trans (S := A ⧸ p) inferInstance inferInstance
  have : Algebra.FiniteType k (a3cc3_deformationAlgebra J ⧸ P) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : Algebra.IsAlgebraic (Polynomial (A ⧸ p)) (a3cc3_deformationAlgebra J ⧸ P) := by
    constructor
    intro b
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨n, f, h1, -⟩ := a3b3_parameter_pow_mul J g
    refine ⟨Polynomial.C (Polynomial.X ^ n) * Polynomial.X -
      Polynomial.C (f.map (Ideal.Quotient.mk p)), ?_, ?_⟩
    · intro h0
      have := congrArg (fun F : Polynomial (Polynomial (A ⧸ p)) => F.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        one_ne_zero, ite_false, sub_zero, Polynomial.coeff_zero] at this
      exact pow_ne_zero n Polynomial.X_ne_zero this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change ψ (Polynomial.X ^ n) * _ - ψ (f.map (Ideal.Quotient.mk p)) = 0
      rw [hψ, ← h1, map_pow]
      simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_mul, map_pow]
      exact sub_self _
  -- dimensions
  have hdimB : ringKrullDim (a3cc3_deformationAlgebra J ⧸ P) = ringKrullDim (A ⧸ p) + 1 := by
    rw [a3b3_ringKrullDim_eq_of_isAlgebraic (k := k) (B := Polynomial (A ⧸ p)) (B' := a3cc3_deformationAlgebra J ⧸ P),
      Polynomial.ringKrullDim_of_isNoetherianRing]
  set Q' := Q.map (Ideal.Quotient.mk P)
  have hker : RingHom.ker (Ideal.Quotient.mk P) ≤ Q := by rw [Ideal.mk_ker]; exact hPQ
  have hQ'p : Q'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have htQ : t ∈ Q := hQ.1.2 (Ideal.mem_span_singleton_self t)
  have hQ'min : Q' ∈ (Ideal.span {Ideal.Quotient.mk P t}).minimalPrimes := by
    refine ⟨⟨hQ'p, ?_⟩, fun q ⟨hq, hspan⟩ hqQ => ?_⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ htQ
    · have hcq : (q.comap (Ideal.Quotient.mk P)).IsPrime := Ideal.comap_isPrime _ _
      have ht' : t ∈ q.comap (Ideal.Quotient.mk P) :=
        hspan (Ideal.mem_span_singleton_self _)
      have hle : q.comap (Ideal.Quotient.mk P) ≤ Q := by
        have := Ideal.comap_mono (f := Ideal.Quotient.mk P) hqQ
        rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hker] at this
      have := hQ.2 ⟨hcq, (Ideal.span_le.2 (Set.singleton_subset_iff.2 ht'))⟩ hle
      calc Q' ≤ (q.comap (Ideal.Quotient.mk P)).map (Ideal.Quotient.mk P) := Ideal.map_mono this
        _ = q := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q
  have htB : Ideal.Quotient.mk P t ≠ 0 := fun h => htP (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hheight : Q'.height = 1 := by
    apply le_antisymm
    · exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q' hQ'min
    · exact (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero htB)).trans (Ideal.height_mono hQ'min.1.2)
  have hformula := a3b3_height_add_ringKrullDim_quotient (k := k) (S := a3cc3_deformationAlgebra J ⧸ P) Q'
  rw [hheight, hdimB, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ)]
    at hformula
  obtain ⟨n, hn, -⟩ := a3b3_exists_ringKrullDim_eq_trdeg (k := k) (A := A ⧸ p)
  have : Algebra.FiniteType A ((a3cc3_deformationAlgebra J) ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ A Q) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType k ((a3cc3_deformationAlgebra J) ⧸ Q) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨m, hm, -⟩ := a3b3_exists_ringKrullDim_eq_trdeg (k := k) (A := a3cc3_deformationAlgebra J ⧸ Q)
  rw [hn, hm] at hformula ⊢
  have : (1 : WithBot ℕ∞) + (m : WithBot ℕ∞) = (n : WithBot ℕ∞) + 1 := by
    simpa using hformula
  have : 1 + m = n + 1 := by exact_mod_cast this
  exact_mod_cast (by omega : m = n)

include k in
/-- Every irreducible component of the normal cone `Spec gr_J A` of a finitely generated algebra
over a field has the dimension of some irreducible component of `Spec A`.
Source: Fulton, *Intersection Theory*, second edition, Appendix B.6.6; theorems
`a3b3_rees_minimalPrime_dim` and `a3b1_specialFiber`. -/
theorem a3b3_cone_minimalPrime_dim (Q : Ideal (a3cc3_normalConeRing J))
    (hQ : Q ∈ minimalPrimes (a3cc3_normalConeRing J)) :
    ∃ p ∈ minimalPrimes A, ringKrullDim (a3cc3_normalConeRing J ⧸ Q) = ringKrullDim (A ⧸ p) := by
  obtain ⟨e, -⟩ := a3b1_specialFiber A J
  set Q₁ := Q.comap e.toRingEquiv.toRingHom
  have hQ₁ : Q₁ ∈ minimalPrimes (a3cc3_specialFiber J) := by
    have h := Ideal.comap_minimalPrimes_eq_of_surjective (f := e.toRingEquiv.toRingHom)
      e.surjective ⊥
    have hb : (⊥ : Ideal (a3cc3_normalConeRing J)).comap e.toRingEquiv.toRingHom = ⊥ := by
      ext x
      simp
    rw [hb] at h
    change Q₁ ∈ (⊥ : Ideal (a3cc3_specialFiber J)).minimalPrimes
    rw [h]
    exact ⟨Q, hQ, rfl⟩
  set Q₂ := Q₁.comap (Ideal.Quotient.mk (Ideal.span {a3cc3_parameter J}))
  have hQ₂ : Q₂ ∈ (Ideal.span {a3cc3_parameter J}).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨Q₁, hQ₁, rfl⟩
  obtain ⟨p, hp, hdim⟩ := a3b3_rees_minimalPrime_dim (k := k) J Q₂ hQ₂
  refine ⟨p, hp, ?_⟩
  rw [← hdim]
  have hle : Ideal.span {a3cc3_parameter J} ≤ Q₂ := hQ₂.1.2
  have h1 : Q₂.map (Ideal.Quotient.mk (Ideal.span {a3cc3_parameter J})) = Q₁ :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q₁
  have h2 : Q = Q₁.map e.toRingEquiv.toRingHom :=
    (Ideal.map_comap_of_surjective _ e.surjective Q).symm
  have e1 := DoubleQuot.quotQuotEquivQuotOfLE hle
  rw [h1] at e1
  exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv Q₁ Q e.toRingEquiv h2)).symm.trans
    (ringKrullDim_eq_of_ringEquiv e1)

end core

section product
open TensorProduct

/-- The map from a domain to the fraction field of a domain containing it is flat: it factors
through the fraction field of the source.
Source: Mathlib, `IsLocalization.lift_comp`, `RingHom.Flat.comp` and `RingHom.Flat.of_isField`. -/
theorem a3b3_flat_toFractionRing {P R : Type u} [CommRing P] [IsDomain P] [CommRing R]
    [IsDomain R] (g : P →+* R) (hg : Function.Injective g) :
    ((algebraMap R (FractionRing R)).comp g).Flat := by
  have hinj : Function.Injective ((algebraMap R (FractionRing R)).comp g) :=
    (IsFractionRing.injective R (FractionRing R)).comp hg
  have hne : ∀ y : nonZeroDivisors P,
      IsUnit (((algebraMap R (FractionRing R)).comp g) y) := fun y => by
    refine IsUnit.mk0 _ fun h => ?_
    exact nonZeroDivisors.coe_ne_zero y (hinj (h.trans (map_zero _).symm))
  rw [← IsLocalization.lift_comp (S := FractionRing P) hne]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.2 inferInstance)
    (RingHom.Flat.of_isField (Field.toIsField _) _)

variable {k R₁ R₂ : Type u} [Field k] [CommRing R₁] [IsDomain R₁] [Algebra k R₁]
  [Algebra.FiniteType k R₁] [CommRing R₂] [IsDomain R₂] [Algebra k R₂] [Algebra.FiniteType k R₂]

/-- Every irreducible component of `Spec (R₁ ⊗ₖ R₂)`, for finitely generated domains over a field,
has dimension `dim R₁ + dim R₂`: a nonzero element of the tensor product of Noether
normalizations acts injectively, because the tensor product of the fraction fields is flat over it,
so no minimal prime meets it.
Source: Hartshorne, *Algebraic Geometry*, Exercise II.3.20; Mathlib,
`RingHom.Flat.tensorProductMap` and `Module.Flat.isSMulRegular_of_nonZeroDivisors`. -/
theorem a3b3_tensor_minimalPrime_dim (P : Ideal (R₁ ⊗[k] R₂))
    (hP : P ∈ minimalPrimes (R₁ ⊗[k] R₂)) :
    ringKrullDim ((R₁ ⊗[k] R₂) ⧸ P) = ringKrullDim R₁ + ringKrullDim R₂ := by
  obtain ⟨a, g₁, hg₁, hf₁⟩ := exists_finite_inj_algHom_of_fg k R₁
  obtain ⟨b, g₂, hg₂, hf₂⟩ := exists_finite_inj_algHom_of_fg k R₂
  have hdim : ∀ {n : ℕ} {R : Type u} [CommRing R] [Algebra k R]
      (g : MvPolynomial (Fin n) k →ₐ[k] R), Function.Injective g → g.Finite →
      ringKrullDim R = n := by
    intro n R _ _ g hg hfin
    let : Algebra (MvPolynomial (Fin n) k) R := g.toAlgebra
    have : Module.Finite (MvPolynomial (Fin n) k) R := hfin
    have : Nontrivial R := hg.nontrivial
    rw [PolynomialCatenary.ringKrullDim_eq_of_isIntegral_of_injective hg,
      MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    simp
  let G := Algebra.TensorProduct.map g₁ g₂
  have hGfin : G.toRingHom.Finite := RingHom.Finite.tensorProductMap hf₁ hf₂
  let e := MvPolynomial.tensorEquivSum (R := k) (S := k) (σ := Fin a) (ι := Fin b)
  have hT : IsDomain (MvPolynomial (Fin a) k ⊗[k] MvPolynomial (Fin b) k) :=
    Function.Injective.isDomain (e.toRingEquiv.toRingHom) e.injective
  -- nonzero elements of the normalization act injectively
  let ι₁ := IsScalarTower.toAlgHom k R₁ (FractionRing R₁)
  let ι₂ := IsScalarTower.toAlgHom k R₂ (FractionRing R₂)
  let ι := Algebra.TensorProduct.map ι₁ ι₂
  have hι : Function.Injective ι :=
    TensorProduct.map_injective_of_flat_flat ι₁.toLinearMap ι₂.toLinearMap
      (IsFractionRing.injective R₁ _) (IsFractionRing.injective R₂ _)
  let F := Algebra.TensorProduct.map (ι₁.comp g₁) (ι₂.comp g₂)
  have hF : F.toRingHom.Flat :=
    RingHom.Flat.tensorProductMap (a3b3_flat_toFractionRing g₁.toRingHom hg₁)
      (a3b3_flat_toFractionRing g₂.toRingHom hg₂)
  have hFG : ∀ s, F s = ι (G s) := by
    intro s
    have : F = ι.comp G := by
      apply Algebra.TensorProduct.ext'
      intro x y
      rfl
    rw [this]
    rfl
  have hreg : ∀ s, s ≠ 0 → G s ∈ nonZeroDivisors (R₁ ⊗[k] R₂) := by
    intro s hs
    rw [mem_nonZeroDivisors_iff]
    have key : ∀ x, x * G s = 0 → x = 0 := by
      intro x hx
      algebraize [F.toRingHom]
      have hsreg : IsSMulRegular (FractionRing R₁ ⊗[k] FractionRing R₂) s :=
        Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs)
      apply hι
      apply hsreg
      change s • ι x = s • ι 0
      rw [map_zero, smul_zero, Algebra.smul_def]
      change F s * ι x = 0
      rw [hFG, ← map_mul, mul_comm, hx, map_zero]
    exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩
  have hcomap : P.comap G.toRingHom = ⊥ := by
    rw [eq_bot_iff]
    intro s hs
    by_contra hne
    exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP) hs
      (hreg s hne)
  -- the quotient is integral and injective over the normalization
  let q : MvPolynomial (Fin a) k ⊗[k] MvPolynomial (Fin b) k →+* (R₁ ⊗[k] R₂) ⧸ P :=
    (Ideal.Quotient.mk P).comp G.toRingHom
  have hqinj : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    have : s ∈ P.comap G.toRingHom := Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 hs)
    rw [hcomap] at this
    exact this
  have hqfin : q.Finite := (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hGfin
  let : Algebra (MvPolynomial (Fin a) k ⊗[k] MvPolynomial (Fin b) k) ((R₁ ⊗[k] R₂) ⧸ P) :=
    q.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin a) k ⊗[k] MvPolynomial (Fin b) k)
      ((R₁ ⊗[k] R₂) ⧸ P) := ⟨hqfin.to_isIntegral⟩
  have : P.IsPrime := hP.1.1
  have : Nontrivial ((R₁ ⊗[k] R₂) ⧸ P) := Ideal.Quotient.nontrivial_iff.2 this.ne_top
  rw [PolynomialCatenary.ringKrullDim_eq_of_isIntegral_of_injective hqinj,
    ringKrullDim_eq_of_ringEquiv e.toRingEquiv, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, hdim g₁ hg₁ hf₁, hdim g₂ hg₂ hf₂]
  simp [ENat.card_eq_coe_fintype_card]

end product

end HodgeLean.Adapters
