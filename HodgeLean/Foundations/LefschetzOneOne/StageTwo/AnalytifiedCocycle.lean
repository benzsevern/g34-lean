module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedTransitionCocycle

/-! The actual holomorphic cocycle obtained by evaluating an algebraic line cocycle. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluate the algebraic transition units with the prescribed ringed-space map on the inverse-image cover.
Source: Serre, GAGA, §2, analytification of locally free sheaves. -/
def analytifiedCocycle (c : Curves.Picard.LineBundles.Cocycle X.left) : Cocycle X where
  I := c.I
  opens i := (TopologicalSpace.Opens.map (analyticToZariski X)).obj (c.opens i)
  covers x := c.covers x.underlying
  value := analytifiedTransition X c
  restrict i j V W hWi hWj hVi hVj hWV := by
    exact analytifyUnitHom_restrict X (c.opens i ⊓ c.opens j)
      (c.value i j (c.opens i ⊓ c.opens j) inf_le_left inf_le_right) (le_inf hVi hVj) hWV
  identity i V hi := by
    exact (congrArg (analytifyUnitHom X (c.opens i ⊓ c.opens i) V (le_inf hi hi))
      (c.identity i (c.opens i ⊓ c.opens i) inf_le_left)).trans
        (map_one (analytifyUnitHom X (c.opens i ⊓ c.opens i) V (le_inf hi hi)))
  cocycle := analytifiedTransition_cocycle X c

#print axioms analytifiedCocycle
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
