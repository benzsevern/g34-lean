module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayColexDefs
import HodgeLean.Foundations.Library.Hilbert.MacaulayColexSteps

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-- Replace adjacent families by families of the same sizes whose lower degree
is a colex initial segment and whose predecessor inclusions still hold.
Source: Clements and Lindström, A generalization of a combinatorial theorem of Macaulay,
J. Combinatorial Theory 7 (1969), 230–238. -/
theorem exists_monomialColexInitial_adjacent_aux {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B C : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hC : ∀ u ∈ C, u.degree = d + 1)
    (hpred : ∀ u ∈ C, ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B) :
    ∃ B' C' : Finset (σ →₀ ℕ),
      B'.card = B.card ∧ C'.card = C.card ∧
      (∀ m ∈ B', m.degree = d) ∧ (∀ u ∈ C', u.degree = d + 1) ∧
      IsMonomialColexInitial e d B' ∧
      (∀ u ∈ C', ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B') := by
  obtain ⟨D, hcard, hdeg, hinit, hle⟩ := exists_monomialColexInitial_card_successors_ge e d B hB
  have hsub : C ⊆ monomialColexSuccessors d B := fun u hu =>
    mem_monomialColexSuccessors.mpr ⟨hC u hu, hpred u hu⟩
  obtain ⟨E, hE, hEcard⟩ :=
    Finset.exists_subset_card_eq ((Finset.card_le_card hsub).trans hle)
  refine ⟨D, E, hcard, hEcard, hdeg, ?_, hinit, ?_⟩
  · exact fun u hu => (mem_monomialColexSuccessors.mp (hE hu)).1
  · exact fun u hu => (mem_monomialColexSuccessors.mp (hE hu)).2

/-- Count the degree-one extensions whose predecessors all lie in a colex
initial segment of the specified Gotzmann size.
Source: Macaulay, Some Properties of Enumeration in the Theory of Modular Systems (1927),
Proc. London Math. Soc. (2) 26, 531–555; Bruns–Herzog, Cohen–Macaulay Rings, §4.2. -/
theorem card_succ_le_gotzmann_of_monomialColexInitial_aux {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d s : ℕ) (a : Fin s → ℕ)
    (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (B C : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hC : ∀ u ∈ C, u.degree = d + 1)
    (hinit : IsMonomialColexInitial e d B)
    (hpred : ∀ u ∈ C, ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B)
    (hcard : B.card = gotzmannExpansionValue a d) :
    C.card ≤ gotzmannExpansionValue a (d + 1) := by
  have hsub : C ⊆ monomialColexSuccessors d B := fun u hu =>
    mem_monomialColexSuccessors.mpr ⟨hC u hu, hpred u hu⟩
  calc
    C.card ≤ (monomialColexSuccessors d B).card := Finset.card_le_card hsub
    _ = ∑ m ∈ B, monomialColexExtensionWeight e m :=
      card_monomialColexSuccessors_eq_sum e d B hB hinit
    _ = gotzmannExpansionValue a (d + 1) :=
      sum_monomialColexExtensionWeight_eq_gotzmann e d s a ha hs hd B hB hinit hcard

end HodgeLean.Foundations.Library.Hilbert
