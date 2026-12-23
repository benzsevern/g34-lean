module

public import HodgeLean.Foundations.LefschetzOneOne.GagaStalkBaseChangeFunctor
public import HodgeLean.Foundations.LefschetzOneOne.GagaPullbackUnitStalk

@[expose] public section

/-! # Invertibility of the actual tensor comparison for the structure module -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.LefschetzOneOne.StalkBaseChange
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : AlgebraicGeometry.ComplexPoint X)

local instance unitSourceCommRing : CommRing (sourceRing X p) := sourceCommRing X p
local instance unitTargetCommRing : CommRing (targetRing X p) := targetCommRing X p

/-- The actual tensor comparison is invertible for the algebraic structure module. -/
theorem comparison_unit_isIso :
    IsIso ((comparison X p).app (Curves.Picard.LineBundles.trivialLine X.left).module) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let eS := ((sheafModuleStalkFunctor (analyticRing X) p).mapIso
      (trivialAnalyticComparison X)).toLinearEquiv ≪≫ₗ
    unitModuleStalkLinearEquiv (analyticRing X).obj p
  exact semilinearStalkBaseChange_bijective_of_coordinates (analytificationScalarStalkMap X p)
    (analytificationModuleStalkMap X (Curves.Picard.LineBundles.trivialLine X.left).module p)
    (unitModuleStalkLinearEquiv X.left.ringCatSheaf.obj p.underlying) eS
    (analytificationUnit_stalk_coordinate X p)

#print axioms comparison_unit_isIso
end HodgeLean.Foundations.LefschetzOneOne.StalkBaseChange
