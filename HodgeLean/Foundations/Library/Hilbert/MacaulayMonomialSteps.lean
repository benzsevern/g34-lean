module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayMonomialStepsProofs

@[expose] public section

/-! # Standard monomials and Macaulay growth

These steps express the implication from degreewise standard-monomial counts
and the Macaulay bound for predecessor families to the graded Hilbert function bound.
-/

open MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

/-- Standard monomials model two adjacent degree quotients and are closed under taking
degree-one predecessors between those degrees.
Source: Eisenbud, Commutative Algebra with a View Toward Algebraic Geometry (1995), §15.3. -/
theorem exists_standardMonomialFamilies_adjacent {σ K : Type*} [Fintype σ] [Field K]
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
      (∀ u ∈ C, ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B) :=
  exists_standardMonomialFamilies_adjacent_aux J d

example {σ K : Type*} [Fintype σ] [Field K] (J : Ideal (MvPolynomial σ K)) (d : ℕ) :
    ∃ B : Finset (σ →₀ ℕ), B.card = Module.finrank K
      (homogeneousSubmodule σ K d ⧸
        (J.restrictScalars K).comap (homogeneousSubmodule σ K d).subtype) := by
  obtain ⟨B, _, hB, _⟩ := exists_standardMonomialFamilies_adjacent J d
  exact ⟨B, hB⟩

/-- The multiset form of Macaulay's bound for two adjacent degrees, evaluated using an
admissible Gotzmann expansion of the earlier cardinality.
Source: Macaulay, Some Properties of Enumeration in the Theory of Modular Systems (1927),
Proc. London Math. Soc. (2) 26, 531–555; Bruns–Herzog, Cohen–Macaulay Rings, §4.2. -/
theorem card_succ_le_gotzmann_of_predecessors {σ : Type*} [Fintype σ]
    (d s : ℕ) (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (B C : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hC : ∀ u ∈ C, u.degree = d + 1)
    (hpred : ∀ u ∈ C, ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B)
    (hcard : B.card = gotzmannExpansionValue a d) :
    C.card ≤ gotzmannExpansionValue a (d + 1) :=
  card_succ_le_gotzmann_of_predecessors_aux d s a ha hs hd B C hB hC hpred hcard

example {σ : Type*} [Fintype σ] (d : ℕ) (hd : 0 < d)
    (a : Fin 0 → ℕ) (C : Finset (σ →₀ ℕ)) (hC : ∀ u ∈ C, u.degree = d + 1)
    (hpred : ∀ u ∈ C, ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ (∅ : Finset (σ →₀ ℕ))) :
    C.card ≤ gotzmannExpansionValue a (d + 1) :=
  card_succ_le_gotzmann_of_predecessors d 0 a (fun _ j _ => Fin.elim0 j)
    (Nat.zero_le d) hd ∅ C (by simp) hC hpred (by simp [gotzmannExpansionValue])

end HodgeLean.Foundations.Library.Hilbert
