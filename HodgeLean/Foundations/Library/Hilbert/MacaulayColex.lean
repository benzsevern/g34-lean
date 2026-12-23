module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayColexProofs

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-! # Colex compression and counting for Macaulay growth

These steps give the implication from the colex compression and count to
the predecessor bound for arbitrary adjacent-degree monomial families.
-/

/-- Replace adjacent families by families of the same sizes whose lower degree
is a colex initial segment and whose predecessor inclusions still hold.
Source: Clements and Lindström, A generalization of a combinatorial theorem of Macaulay,
J. Combinatorial Theory 7 (1969), 230–238. -/
theorem exists_monomialColexInitial_adjacent {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B C : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hC : ∀ u ∈ C, u.degree = d + 1)
    (hpred : ∀ u ∈ C, ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B) :
    ∃ B' C' : Finset (σ →₀ ℕ),
      B'.card = B.card ∧ C'.card = C.card ∧
      (∀ m ∈ B', m.degree = d) ∧ (∀ u ∈ C', u.degree = d + 1) ∧
      IsMonomialColexInitial e d B' ∧
      (∀ u ∈ C', ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B') :=
  exists_monomialColexInitial_adjacent_aux e d B C hB hC hpred

example {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B C : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hC : ∀ u ∈ C, u.degree = d + 1)
    (hpred : ∀ u ∈ C, ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B) :
    ∃ B' C' : Finset (σ →₀ ℕ),
      B'.card = B.card ∧ C'.card = C.card ∧
      (∀ m ∈ B', m.degree = d) ∧ (∀ u ∈ C', u.degree = d + 1) ∧
      IsMonomialColexInitial e d B' ∧
      (∀ u ∈ C', ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B') :=
  exists_monomialColexInitial_adjacent e d B C hB hC hpred

/-- Count the degree-one extensions whose predecessors all lie in a colex
initial segment of the specified Gotzmann size.
Source: Macaulay, Some Properties of Enumeration in the Theory of Modular Systems (1927),
Proc. London Math. Soc. (2) 26, 531–555; Bruns–Herzog, Cohen–Macaulay Rings, §4.2. -/
theorem card_succ_le_gotzmann_of_monomialColexInitial {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d s : ℕ) (a : Fin s → ℕ)
    (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (B C : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hC : ∀ u ∈ C, u.degree = d + 1)
    (hinit : IsMonomialColexInitial e d B)
    (hpred : ∀ u ∈ C, ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B)
    (hcard : B.card = gotzmannExpansionValue a d) :
    C.card ≤ gotzmannExpansionValue a (d + 1) :=
  card_succ_le_gotzmann_of_monomialColexInitial_aux e d s a ha hs hd B C hB hC hinit hpred hcard

example {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d s : ℕ) (a : Fin s → ℕ)
    (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (B C : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hC : ∀ u ∈ C, u.degree = d + 1)
    (hinit : IsMonomialColexInitial e d B)
    (hpred : ∀ u ∈ C, ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B)
    (hcard : B.card = gotzmannExpansionValue a d) :
    C.card ≤ gotzmannExpansionValue a (d + 1) :=
  card_succ_le_gotzmann_of_monomialColexInitial e d s a ha hs hd B C hB hC hinit hpred hcard

end HodgeLean.Foundations.Library.Hilbert
