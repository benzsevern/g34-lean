module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayColexDefs

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-- Degree-`d + 1` exponents with every degree-one predecessor in `B`.
Source: Macaulay, Proc. London Math. Soc. (2) 26 (1927), 531–555. -/
noncomputable def monomialColexSuccessors {σ : Type*} [Fintype σ]
    (d : ℕ) (B : Finset (σ →₀ ℕ)) : Finset (σ →₀ ℕ) := by
  classical
  exact (Finsupp.finite_of_degree_eq (d + 1)).toFinset.filter fun u =>
    ∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B

theorem mem_monomialColexSuccessors {σ : Type*} [Fintype σ] {d : ℕ}
    {B : Finset (σ →₀ ℕ)} {u : σ →₀ ℕ} :
    u ∈ monomialColexSuccessors d B ↔
      u.degree = d + 1 ∧ (∀ i, 1 ≤ u i → u - Finsupp.single i 1 ∈ B) := by
  classical
  simp [monomialColexSuccessors]

example {σ : Type*} [Fintype σ] {B : Finset (σ →₀ ℕ)} {u : σ →₀ ℕ}
    {d : ℕ} (hu : u ∈ monomialColexSuccessors d B) : u.degree = d + 1 :=
  (mem_monomialColexSuccessors.mp hu).1

/-- The number of variables that can be inserted as a least variable of `m`.
Source: Macaulay, Proc. London Math. Soc. (2) 26 (1927), 531–555. -/
noncomputable def monomialColexExtensionWeight {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (m : σ →₀ ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => ∀ j ∈ m.support, e i ≤ e j).card

example {σ : Type*} [Fintype σ] (e : σ ≃ Fin (Fintype.card σ)) :
    monomialColexExtensionWeight e 0 = Fintype.card σ := by
  classical
  simp [monomialColexExtensionWeight]

end HodgeLean.Foundations.Library.Hilbert
