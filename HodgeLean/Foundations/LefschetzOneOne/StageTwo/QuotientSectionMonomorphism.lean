module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawCycleQuotientSection

@[expose] public section

/-! Injectivity of actual quotient sections in singular one-cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Sections of the specified singular zero-cochain quotient inject into singular one-cochain sections on every analytic open.
Source: Bredon, Sheaf Theory, second edition, III.1; Mathlib kernelComparison_comp_ι. -/
theorem singularQuotientToOne_sections_mono (X : Over (Spec ↧ℂ)) [LocallyOfFiniteType X.hom]
    (U : Opens (ComplexPoint X)) :
    Mono ((TopCat.Sheaf.supportEvaluation (TopCat.of (ComplexPoint X)) U).map
      (singularQuotientToOne (TopCat.of (ComplexPoint X)))) := by
  let T := TopCat.of (ComplexPoint X)
  let E := TopCat.Sheaf.supportEvaluation T U
  change Mono (E.map (singularQuotientToOne T))
  rw [← singularQuotientClosedOne_ι T, E.map_comp]
  change Mono (E.map (complexPointFirstCyclesIso X).hom ≫
    E.map (kernel.ι (singularCochainSheafCoboundary ℚ T 1)))
  have hkernel : Mono (E.map (kernel.ι (singularCochainSheafCoboundary ℚ T 1))) := by
    let forget := sheafToPresheaf (Opens.grothendieckTopology T) AddCommGrpCat
    let eval := (evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (Opposite.op U)
    change Mono ((forget ⋙ eval).map (kernel.ι (singularCochainSheafCoboundary ℚ T 1)))
    exact (forget ⋙ eval).map_mono _
  exact @mono_comp _ _ _ _ _ _ inferInstance _ hkernel

#print axioms singularQuotientToOne_sections_mono
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
