module

public import HodgeLean.Foundations.LefschetzOneOne.GagaPullbackStalkMap
public import HodgeLean.Foundations.LefschetzOneOne.GagaCommutativeStalk
public import HodgeLean.Foundations.LefschetzOneOne.GagaStalkBaseChange

@[expose] public section

/-! # The tensor comparison for actual analytification stalks -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Analytic
open scoped TensorProduct
namespace HodgeLean.Foundations.LefschetzOneOne

/-- The actual adjunction-unit stalk map induces the tensor comparison for analytification. -/
def analytificationStalkBaseChangeMap (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (M : X.left.Modules) (p : AlgebraicGeometry.ComplexPoint X) :
    letI : CommRing ↑(TopCat.Presheaf.stalk (C := RingCat) (X := TopCat.of X.left)
      X.left.ringCatSheaf.obj p.underlying) := ringValuedStalkCommRing X.left.presheaf p.underlying
    letI : CommRing ↑(TopCat.Presheaf.stalk (C := RingCat)
      (X := TopCat.of (AlgebraicGeometry.ComplexPoint X)) (analyticRing X).obj p) :=
      ringValuedStalkCommRing (f4_analytification X).atlas.holSheafRing.obj p
    letI := (analytificationScalarStalkMap X p).toAlgebra
    (TopCat.Presheaf.stalk (C := RingCat) (X := TopCat.of (AlgebraicGeometry.ComplexPoint X))
      (analyticRing X).obj p ⊗[
        TopCat.Presheaf.stalk (C := RingCat) (X := TopCat.of X.left)
          X.left.ringCatSheaf.obj p.underlying]
        (sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying).obj M) →ₗ[
      TopCat.Presheaf.stalk (C := RingCat) (X := TopCat.of (AlgebraicGeometry.ComplexPoint X))
        (analyticRing X).obj p]
      (sheafModuleStalkFunctor (analyticRing X) p).obj ((analytifyModules X).obj M) := by
  letI : CommRing ↑(TopCat.Presheaf.stalk (C := RingCat) (X := TopCat.of X.left)
    X.left.ringCatSheaf.obj p.underlying) := ringValuedStalkCommRing X.left.presheaf p.underlying
  letI : CommRing ↑(TopCat.Presheaf.stalk (C := RingCat)
    (X := TopCat.of (AlgebraicGeometry.ComplexPoint X)) (analyticRing X).obj p) :=
    ringValuedStalkCommRing (f4_analytification X).atlas.holSheafRing.obj p
  exact semilinearStalkBaseChange (analytificationScalarStalkMap X p)
    (analytificationModuleStalkMap X M p)

#print axioms analytificationStalkBaseChangeMap
end HodgeLean.Foundations.LefschetzOneOne
