module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedCocycleTransition

/-! The cocycle identity survives the fixed evaluation of regular transition units. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluating regular transition units on a common analytic open preserves their actual cocycle equation.
Source: Serre, GAGA, §2; Hartshorne, Algebraic Geometry, II.6, local trivializations. -/
theorem analytifiedTransition_cocycle (c : Curves.Picard.LineBundles.Cocycle X.left)
    (i j k : c.I) (V : Open X)
    (hi : V ≤ (TopologicalSpace.Opens.map (analyticToZariski X)).obj (c.opens i))
    (hj : V ≤ (TopologicalSpace.Opens.map (analyticToZariski X)).obj (c.opens j))
    (hk : V ≤ (TopologicalSpace.Opens.map (analyticToZariski X)).obj (c.opens k)) :
    analytifiedTransition X c i j V hi hj * analytifiedTransition X c j k V hj hk =
      analytifiedTransition X c i k V hi hk := by
  let U := c.opens i ⊓ c.opens j ⊓ c.opens k
  have hUi : U ≤ c.opens i := inf_le_left.trans inf_le_left
  have hUj : U ≤ c.opens j := inf_le_left.trans inf_le_right
  have hUk : U ≤ c.opens k := inf_le_right
  have hV : V ≤ (TopologicalSpace.Opens.map (analyticToZariski X)).obj U :=
    le_inf (le_inf hi hj) hk
  rw [analytifiedTransition_of_source X c i j U hUi hUj V hV,
    analytifiedTransition_of_source X c j k U hUj hUk V hV,
    analytifiedTransition_of_source X c i k U hUi hUk V hV,
    ← (analytifyUnitHom X U V hV).map_mul, c.cocycle]

#print axioms analytifiedTransition_cocycle
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
