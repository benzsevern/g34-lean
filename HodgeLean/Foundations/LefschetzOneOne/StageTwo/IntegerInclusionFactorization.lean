module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegerConstantPresheaf

@[expose] public section

/-! Literal integer sections under the fixed sheafification inclusion. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual integral inclusion sends sheafified literal integers to their constant holomorphic functions. -/
theorem integerInclusion_factorization (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    toSheafify (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      ((Functor.const (Opens (TopCat.of (ComplexPoint X)))ᵒᵖ).obj (AddCommGrpCat.of ℤ)) ≫
      (integerInclusion X).hom = integerConstantPresheafMap X := by
  rw [integerInclusion_sheafify]
  exact toSheafify_sheafifyLift _ _ _

#print axioms integerInclusion_factorization
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
