module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayColexStepsProofs

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-! # Finite colex successor counts

These steps give the implication from initial-segment extremality and
least-variable fiber counts to the two Macaulay colex targets.
-/

/-- A colex initial segment of the same size maximizes the successor count.
Source: Clements and Lindström, J. Combinatorial Theory 7 (1969), 230–238. -/
theorem exists_monomialColexInitial_card_successors_ge {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) :
    ∃ B' : Finset (σ →₀ ℕ), B'.card = B.card ∧ (∀ m ∈ B', m.degree = d) ∧
      IsMonomialColexInitial e d B' ∧
      (monomialColexSuccessors d B).card ≤ (monomialColexSuccessors d B').card :=
  exists_monomialColexInitial_card_successors_ge_aux e d B hB

example {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) :
    ∃ B' : Finset (σ →₀ ℕ), B'.card = B.card ∧ (∀ m ∈ B', m.degree = d) ∧
      IsMonomialColexInitial e d B' ∧
      (monomialColexSuccessors d B).card ≤ (monomialColexSuccessors d B').card :=
  exists_monomialColexInitial_card_successors_ge e d B hB

/-- Partition successors of an initial segment by deletion of their least variable.
Source: Macaulay, Proc. London Math. Soc. (2) 26 (1927), 531–555. -/
theorem card_monomialColexSuccessors_eq_sum {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hinit : IsMonomialColexInitial e d B) :
    (monomialColexSuccessors d B).card = ∑ m ∈ B, monomialColexExtensionWeight e m :=
  card_monomialColexSuccessors_eq_sum_aux e d B hB hinit

example {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hinit : IsMonomialColexInitial e d B) :
    (monomialColexSuccessors d B).card = ∑ m ∈ B, monomialColexExtensionWeight e m :=
  card_monomialColexSuccessors_eq_sum e d B hB hinit

/-- Evaluate the sum of least-variable insertion weights of an initial segment.
Source: Macaulay, Proc. London Math. Soc. (2) 26 (1927), 531–555. -/
theorem sum_monomialColexExtensionWeight_eq_gotzmann {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d s : ℕ) (a : Fin s → ℕ)
    (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (B : Finset (σ →₀ ℕ)) (hB : ∀ m ∈ B, m.degree = d)
    (hinit : IsMonomialColexInitial e d B) (hcard : B.card = gotzmannExpansionValue a d) :
    (∑ m ∈ B, monomialColexExtensionWeight e m) = gotzmannExpansionValue a (d + 1) :=
  sum_monomialColexExtensionWeight_eq_gotzmann_aux e d s a ha hs hd B hB hinit hcard

example {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d s : ℕ) (a : Fin s → ℕ)
    (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (B : Finset (σ →₀ ℕ)) (hB : ∀ m ∈ B, m.degree = d)
    (hinit : IsMonomialColexInitial e d B) (hcard : B.card = gotzmannExpansionValue a d) :
    (∑ m ∈ B, monomialColexExtensionWeight e m) = gotzmannExpansionValue a (d + 1) :=
  sum_monomialColexExtensionWeight_eq_gotzmann e d s a ha hs hd B hB hinit hcard

end HodgeLean.Foundations.Library.Hilbert
