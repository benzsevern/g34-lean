module

public import HodgeLean.Foundations.Program.VariationHodge

@[expose] public section

/-! # Transversality for effective weight-one filtrations -/
noncomputable section
open Manifold
namespace HodgeLean.Foundations.Program

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace B] [ChartedSpace E B]

/-- A decreasing filtration supported in degrees zero and one is transversal for the
flat connection. This applies to every effective weight-one inverse image.
Source: Griffiths, Periods of integrals III, Publ. Math. IHÉS 38 (1970), §1.
-/
theorem boundary_weightOne_transversal (L : d1_LocalSystem B)
    (F : ℤ → ∀ b, Submodule ℂ (L.cFiber b))
    (hanti : ∀ b, Antitone (fun p ↦ F p b))
    (hzero : ∀ b, F 0 b = ⊤) (htwo : ∀ b, F 2 b = ⊥) :
    L.IsTransversal E F := by
  intro U hU hUo b₀ p s _ hs b v
  by_cases hp : p ≤ 1
  · have htop : F (p - 1) b = ⊤ := top_unique (by
      rw [← hzero b]
      exact hanti b (by omega))
    rw [htop]
    exact Submodule.mem_top
  · have hs0 : ∀ c : U, s c = 0 := by
      intro c
      have hmem := (hanti c (show 2 ≤ p by omega)) (hs c)
      simpa only [htwo c, Submodule.mem_bot] using hmem
    have hc : L.flatCoord U hU b₀ s = fun _ ↦ 0 := by
      funext c
      by_cases h : c ∈ U
      · rw [d1per_flatCoord_of_mem L U hU b₀ s h, hs0 ⟨c, h⟩, map_zero]
      · simp only [d1_LocalSystem.flatCoord, h, ↓reduceDIte]
    have hd : d1_flatDeriv E (fun _ : B ↦ (0 : L.cFiber b₀)) b v = 0 := by
      unfold d1_flatDeriv
      have hz : d1_coord (L.cFiber b₀) ∘ (fun _ : B ↦ (0 : L.cFiber b₀)) =
          fun _ ↦ 0 := by funext c; exact (d1_coord (L.cFiber b₀)).map_zero
      rw [hz, mfderiv_const]
      exact (d1_coord (L.cFiber b₀)).symm.map_zero
    simp only [d1_LocalSystem.connection, hc, hd, map_zero]
    exact Submodule.zero_mem _

end HodgeLean.Foundations.Program
