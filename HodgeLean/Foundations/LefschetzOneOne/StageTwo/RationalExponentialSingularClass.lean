module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RationalFrameChernYoneda
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExponentialSingularQuotientMap

@[expose] public section

/-! The actual rationalized exponential extension is the singular quotient boundary extension. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
attribute [local instance] analyticHasDerivedCategory

/-- The actual rationalized normalized exponential extension maps to the singular quotient extension with its literal unit morphism.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.31; Bredon III.1. -/
theorem rationalExponentialClass_singular (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    rationalExponentialClass X =
      (Abelian.Ext.mk₀.{0} (unitRationalQuotient X)).comp
        (ShortComplex.ShortExact.extClass.{0}
          (singularZeroQuotient_shortExact (TopCat.of (ComplexPoint X)))) (zero_add 1) := by
  exact ShortComplex.ShortExact.extClass_naturality.{0} (checked_exponentialSequence X)
    (singularZeroQuotient_shortExact (TopCat.of (ComplexPoint X)))
    (exponentialToSingularQuotient X)

#print axioms rationalExponentialClass_singular
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
