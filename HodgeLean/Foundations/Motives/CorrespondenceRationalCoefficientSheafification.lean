module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantCoefficientSheafification
public import HodgeLean.RealDefs.Filtration

@[expose] public section

/-! # Normalization of the actual constant coefficient map
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Sheafification of the actual rational coefficient map is the retained constant-sheaf map. -/
theorem constantAdditivePresheafMap_rational_sheafification (X : Over (Spec ↧ℂ)) :
    (additiveSheafificationFunctor (TopCat.of (ComplexPoint X))).map
      (constantAdditivePresheafMap (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint X))) =
        fieldToComplexConstantSheaf ℚ X := by
  rfl

end HodgeLean.Foundations.Motives
