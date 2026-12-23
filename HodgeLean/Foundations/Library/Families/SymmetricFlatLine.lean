module

public import HodgeLean.Foundations.Library.Families.SymmetricFlatLineProofs

/-! # Analytic triviality of a symmetric flat line

Implication from integral Chern vanishing and the identity fibre actions at
all half-periods of a complex abelian variety. -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.SymmetricFlatLine

/-- A symmetric line of integral Chern class zero is analytically trivial if
its inversion acts by the identity at every half-period, including the origin.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §2.2, Thm. 2.2.3 and §4.7, Prop. 4.7.2. -/
theorem analyticUnit_of_integralChernClass_zero_of_fixedLineAction_eq_refl
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left)
    (ιL : (Scheme.Modules.pullback ι[X].left).obj L.module ≅ L.module)
    (hchern : integralChernClass X
      (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L))) = 0)
    (hsign : ∀ (p : ComplexPoint X) (hp : p.left ≫ ι[X].left = p.left),
      fixedLineAction L ι[X].left p.left hp ιL = Iso.refl _) :
    Nonempty ((AnalyticPullback.analytifiedLine X L).module ≅ (trivialAnalyticLine X).module) :=
  analyticUnit_of_integralChernClass_zero_of_fixedLineAction_eq_refl_aux X L ιL hchern hsign

#print axioms analyticUnit_of_integralChernClass_zero_of_fixedLineAction_eq_refl

end HodgeLean.Foundations.Library.Families.SymmetricFlatLine
