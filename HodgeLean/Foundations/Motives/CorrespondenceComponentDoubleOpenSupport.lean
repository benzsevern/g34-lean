module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentSupportHomeomorph
public import HodgeLean.Foundations.Motives.CorrespondenceSupportedRealization
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open

@[expose] public section

/-! # Original component double-open inclusions into the original prime support -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular Classical
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original composite of both component open inclusions and the
original ambient closed component inclusion.
Source: Hartshorne, Algebraic Geometry, II.3. -/
def componentDoubleOpenInclusion (X : Over (Spec ↧ℂ)) (w : X.left)
    (V : (a2r_component X w).left.Opens) (U : V.toScheme.Opens) :
    openScheme (openScheme (a2r_component X w) V) U ⟶ X :=
  openInclusion (openScheme (a2r_component X w) V) U ≫ openInclusion (a2r_component X w) V ≫
    Over.homMk (cycleComponentι X.left w) rfl

/-- The actual continuous map of the double-open component points into the
original prime support, retaining both original open inclusions.
Source: Hartshorne, Algebraic Geometry, II.3; closed-immersion analytification. -/
def componentDoubleOpenSupportMap
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (w : X.left) (V : (a2r_component X w).left.Opens) (U : V.toScheme.Opens) :
    C(ComplexPoint (openScheme (openScheme (a2r_component X w) V) U),
      a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single w (1 : ℚ))) :=
  (⟨(componentPointSupportHomeomorph X w).trans
      (Homeomorph.setCongr (prime_cycle_analytic_support X w).symm),
    ((componentPointSupportHomeomorph X w).trans
      (Homeomorph.setCongr (prime_cycle_analytic_support X w).symm)).continuous⟩ :
      C(ComplexPoint (a2r_component X w),
        a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single w (1 : ℚ)))).comp
    ((Point.continuousMap (openInclusion (a2r_component X w) V)).comp
      (Point.continuousMap (openInclusion (openScheme (a2r_component X w) V) U)))

end HodgeLean.Foundations.Motives
