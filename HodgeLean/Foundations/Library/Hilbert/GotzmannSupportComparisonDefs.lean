module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayColexDefs

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-- Replacing an occupied variable by one of smaller rank preserves membership.
Source: Bigatti, Upper bounds for the Betti numbers of a given Hilbert function,
Comm. Algebra 21 (1993), 2317–2334 (strongly stable families, with reversed orientation). -/
def IsMonomialDownwardStable {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (B : Finset (σ →₀ ℕ)) : Prop :=
  ∀ ⦃m⦄, m ∈ B → ∀ ⦃i j⦄, e i < e j → 1 ≤ m j →
    m - Finsupp.single j 1 + Finsupp.single i 1 ∈ B

example {σ : Type*} [Fintype σ] (e : σ ≃ Fin (Fintype.card σ)) :
    IsMonomialDownwardStable e ∅ := by
  intro m hm
  exact (Finset.notMem_empty m hm).elim

/-- The members supported on variables of rank at least the given rank.
Source: Bigatti, Comm. Algebra 21 (1993), 2317–2334 (cumulative variable counts). -/
noncomputable def monomialSupportTail {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (B : Finset (σ →₀ ℕ)) (i : σ) :
    Finset (σ →₀ ℕ) := by
  classical
  exact B.filter fun m => ∀ j ∈ m.support, e i ≤ e j

example {σ : Type*} [Fintype σ] (e : σ ≃ Fin (Fintype.card σ)) (i : σ) :
    monomialSupportTail e ∅ i = ∅ := by
  simp [monomialSupportTail]

end HodgeLean.Foundations.Library.Hilbert
