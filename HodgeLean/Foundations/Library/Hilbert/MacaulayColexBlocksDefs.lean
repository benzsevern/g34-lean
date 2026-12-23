module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayUpperShadowDefs

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-- A block of monomials obtained by fixing a prefix in the descending variable list
and varying the remaining degree over variables of rank at most `k`.
Source: Macaulay, Proc. London Math. Soc. (2) 26 (1927), 531–555. -/
noncomputable def monomialColexBlock {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (k r : ℕ) (prefixMonomial : σ →₀ ℕ) :
    Finset (σ →₀ ℕ) := by
  classical
  exact ((monomialDegreeSlice σ r).filter
    (fun m => ∀ j ∈ m.support, (e j).val ≤ k)).image (prefixMonomial + ·)

example {σ : Type*} [Fintype σ] (e : σ ≃ Fin (Fintype.card σ)) (k : ℕ)
    (prefixMonomial : σ →₀ ℕ) : prefixMonomial ∈ monomialColexBlock e k 0 prefixMonomial := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨0, Finset.mem_filter.mpr ⟨?_, ?_⟩, add_zero _⟩
  · simp [monomialDegreeSlice]
  · simp

end HodgeLean.Foundations.Library.Hilbert
