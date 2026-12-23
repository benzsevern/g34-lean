module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannBridgeDefs
public import Mathlib.Data.Finsupp.Weight
import HodgeLean.Foundations.Library.Hilbert.MacaulayColex
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.RingTheory.MvPolynomial.Groebner

@[expose] public section

open MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

private noncomputable def standardExponents {σ K : Type*} [Fintype σ] [Field K]
    (m : MonomialOrder σ) (J : Ideal (MvPolynomial σ K)) (n : ℕ) : Finset (σ →₀ ℕ) := by
  classical
  exact (Finsupp.finite_of_degree_eq n).toFinset.filter fun e =>
    ¬ ∃ p : MvPolynomial σ K, p ∈ J ∧ p.IsHomogeneous n ∧ p ≠ 0 ∧ m.degree p = e

private theorem mem_standardExponents {σ K : Type*} [Fintype σ] [Field K]
    {m : MonomialOrder σ} {J : Ideal (MvPolynomial σ K)} {n : ℕ} {e : σ →₀ ℕ} :
    e ∈ standardExponents m J n ↔ e.degree = n ∧
      ¬ ∃ p : MvPolynomial σ K, p ∈ J ∧ p.IsHomogeneous n ∧ p ≠ 0 ∧ m.degree p = e := by
  classical
  simp [standardExponents]

private theorem card_standardExponents {σ K : Type*} [Fintype σ] [Field K]
    (m : MonomialOrder σ) (J : Ideal (MvPolynomial σ K)) (n : ℕ) :
    (standardExponents m J n).card = Module.finrank K
      (homogeneousSubmodule σ K n ⧸
        (J.restrictScalars K).comap (homogeneousSubmodule σ K n).subtype) := by
  classical
  let E := standardExponents m J n
  let H := homogeneousSubmodule σ K n
  let N := (J.restrictScalars K).comap H.subtype
  let S := AddMonoidAlgebra.supported K K (E : Set (σ →₀ ℕ))
  have hSH : S ≤ H := by
    rw [show H = homogeneousSubmodule σ K n from rfl, homogeneousSubmodule_eq_finsupp_supported]
    intro p hp
    exact AddMonoidAlgebra.mem_supported.mpr fun e he =>
      (mem_standardExponents.mp (AddMonoidAlgebra.mem_supported.mp hp he)).1
  let q : S →ₗ[K] H ⧸ N := N.mkQ.comp (Submodule.inclusion hSH)
  have hq : Function.Bijective q := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply (LinearMap.ker_eq_bot').mpr
      intro p hp
      have hpJ : p.val ∈ J := (Submodule.Quotient.mk_eq_zero N).mp hp
      apply Subtype.ext
      by_contra hp0
      have hmem := m.degree_mem_support hp0
      have he : m.degree p.val ∈ E :=
        AddMonoidAlgebra.mem_supported.mp p.property hmem
      exact (mem_standardExponents.mp he).2 ⟨p.val, hpJ, hSH p.property, hp0, rfl⟩
    · intro y
      obtain ⟨f, rfl⟩ := N.mkQ_surjective y
      let D : Set (MvPolynomial σ K) := {p | p ∈ J ∧ p.IsHomogeneous n ∧ p ≠ 0}
      obtain ⟨g, r, hsum, -, hr⟩ := m.div_set (B := D)
        (fun p hp => (m.isUnit_leadingCoeff).mpr hp.2.2) f.val
      have hrS : homogeneousComponent n r ∈ S := by
        apply AddMonoidAlgebra.mem_supported.mpr
        intro e he
        change e ∈ (homogeneousComponent n r).support at he
        rw [support_homogeneousComponent, Finset.mem_filter] at he
        apply mem_standardExponents.mpr
        refine ⟨he.2, ?_⟩
        rintro ⟨p, hpJ, hpn, hp0, rfl⟩
        exact hr _ he.1 p ⟨hpJ, hpn, hp0⟩ le_rfl
      refine ⟨⟨_, hrS⟩, ?_⟩
      symm
      apply (Submodule.Quotient.eq N).mpr
      change f.val - homogeneousComponent n r ∈ J
      have hcomp := congrArg (fun p => homogeneousComponent n p) hsum
      change homogeneousComponent n f.val = _ at hcomp
      rw [homogeneousComponent_eq_self f.property, map_add, Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum] at hcomp
      rw [hcomp, add_sub_cancel_right]
      apply Submodule.sum_mem
      intro p _
      change weightedHomogeneousComponent (1 : σ → ℕ) n (g p * p.val) ∈ J
      have hp : p.val.IsWeightedHomogeneous (1 : σ → ℕ) n := p.property.2.1
      rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
        (f := g p) hp (le_refl n)]
      exact J.mul_mem_left _ p.property.1
  rw [← (LinearEquiv.ofBijective q hq).finrank_eq,
    (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) (E : Set (σ →₀ ℕ))).finrank_eq,
    Module.finrank_finsupp_self]
  exact (Fintype.card_coe E).symm

/-- Standard monomials model two adjacent degree quotients and are closed under taking
degree-one predecessors between those degrees.
Source: Eisenbud, Commutative Algebra with a View Toward Algebraic Geometry (1995), §15.3. -/
theorem exists_standardMonomialFamilies_adjacent_aux {σ K : Type*} [Fintype σ] [Field K]
    (J : Ideal (MvPolynomial σ K)) (d : ℕ) :
    ∃ B C : Finset (σ →₀ ℕ),
      B.card = Module.finrank K
        (homogeneousSubmodule σ K d ⧸
          (J.restrictScalars K).comap (homogeneousSubmodule σ K d).subtype) ∧
      C.card = Module.finrank K
        (homogeneousSubmodule σ K (d + 1) ⧸
          (J.restrictScalars K).comap (homogeneousSubmodule σ K (d + 1)).subtype) ∧
      (∀ m ∈ B, m.degree = d) ∧
      (∀ u ∈ C, u.degree = d + 1) ∧
      (∀ u ∈ C, ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B) := by
  classical
  let e := Fintype.equivFin σ
  letI : LinearOrder σ := LinearOrder.lift' e e.injective
  let m : MonomialOrder σ := MonomialOrder.degLex
  refine ⟨standardExponents m J d, standardExponents m J (d + 1),
    card_standardExponents m J d, card_standardExponents m J (d + 1),
    fun x hx => (mem_standardExponents.mp hx).1,
    fun x hx => (mem_standardExponents.mp hx).1, ?_⟩
  intro u hu i hi
  have hsingle : Finsupp.single i 1 ≤ u := Finsupp.single_le_iff.mpr hi
  have hadd := add_tsub_cancel_of_le hsingle
  have hu' := (mem_standardExponents.mp hu).1
  apply mem_standardExponents.mpr
  refine ⟨?_, ?_⟩
  · have h := congrArg Finsupp.degree hadd
    rw [map_add, Finsupp.degree_single, hu'] at h
    omega
  · rintro ⟨p, hpJ, hpn, hp0, hpdeg⟩
    apply (mem_standardExponents.mp hu).2
    have hx0 : (X i : MvPolynomial σ K) ≠ 0 := X_ne_zero i
    refine ⟨X i * p, J.mul_mem_left _ hpJ, ?_, mul_ne_zero hx0 hp0, ?_⟩
    · simpa only [Nat.add_comm] using (isHomogeneous_X K i).mul hpn
    · rw [m.degree_mul hx0 hp0, m.degree_X, hpdeg, hadd]

/-- The multiset form of Macaulay's bound for two adjacent degrees, evaluated using an
admissible Gotzmann expansion of the earlier cardinality.
Source: Macaulay, Some Properties of Enumeration in the Theory of Modular Systems (1927),
Proc. London Math. Soc. (2) 26, 531–555; Bruns–Herzog, Cohen–Macaulay Rings, §4.2. -/
theorem card_succ_le_gotzmann_of_predecessors_aux {σ : Type*} [Fintype σ]
    (d s : ℕ) (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (B C : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hC : ∀ u ∈ C, u.degree = d + 1)
    (hpred : ∀ u ∈ C, ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B)
    (hcard : B.card = gotzmannExpansionValue a d) :
    C.card ≤ gotzmannExpansionValue a (d + 1) := by
  let e := Fintype.equivFin σ
  obtain ⟨B', C', hBcard, hCcard, hB', hC', hinit, hpred'⟩ :=
    exists_monomialColexInitial_adjacent e d B C hB hC hpred
  rw [← hCcard]
  exact card_succ_le_gotzmann_of_monomialColexInitial e d s a ha hs hd
    B' C' hB' hC' hinit hpred' (hBcard.trans hcard)

#print axioms exists_standardMonomialFamilies_adjacent_aux

end HodgeLean.Foundations.Library.Hilbert
