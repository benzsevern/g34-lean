module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- An open family containing every point covers the terminal object of the open site.
Source: Mathlib Opens.grothendieckTopology and GrothendieckTopology.CoversTop. -/
theorem opens_coversTop_of_pointwise {T : Type*} [TopologicalSpace T]
    {ι : Type*} (U : ι → Opens T) (h : ∀ x : T, ∃ i, x ∈ U i) :
    (Opens.grothendieckTopology T).CoversTop U := by
  intro V x hx
  obtain ⟨i, hi⟩ := h x
  exact ⟨V ⊓ U i, homOfLE inf_le_left, ⟨i, ⟨homOfLE inf_le_right⟩⟩, hx, hi⟩

#print axioms opens_coversTop_of_pointwise
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
