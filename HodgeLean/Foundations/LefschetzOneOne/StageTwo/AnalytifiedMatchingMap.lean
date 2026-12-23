module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedMatchingLinear

/-! The actual morphism from algebraic matching modules to their evaluated analytic pushforward. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluate actual algebraic matching sections as a morphism into the prescribed analytic module pushforward.
Source: Serre, GAGA, §2, analytification of locally free sheaves. -/
def evaluatedMatchingHom (c : Curves.Picard.LineBundles.Cocycle X.left) :
    Curves.Picard.LineBundles.Matching.sheaf c ⟶
      (SheafOfModules.pushforward.{0} (analytificationRingMap X)).obj
        (Matching.sheaf (analytifiedCocycle X c)) where
  val :=
    { app := fun U => evaluatedMatchingLinear X c U.unop
      naturality := by
        intro U V f
        ext s
        exact evaluatedMatchingSection_restrict X c f.unop.le s }

#print axioms evaluatedMatchingHom
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
