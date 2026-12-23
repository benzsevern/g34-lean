module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannBridgeDefs
public import Mathlib.Data.Finsupp.Weight

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-- An initial segment among degree-`d` monomials, ordered by their exponents
at the greatest variable where they differ.
Source: Clements and Lindström, A generalization of a combinatorial theorem of Macaulay,
J. Combinatorial Theory 7 (1969), 230–238. -/
def IsMonomialColexInitial {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ)) : Prop :=
  ∀ v ∈ B, ∀ u : σ →₀ ℕ, u.degree = d →
    (∃ i, u i < v i ∧ ∀ j, e i < e j → u j = v j) → u ∈ B

example {σ : Type*} [Fintype σ] (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) :
    IsMonomialColexInitial e d ∅ := by
  intro v hv
  simp at hv

end HodgeLean.Foundations.Library.Hilbert
