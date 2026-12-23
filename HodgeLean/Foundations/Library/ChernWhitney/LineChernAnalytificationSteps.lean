module

public import HodgeLean.Foundations.Library.ChernWhitney.LineChernAnalytificationStepsProofs

/-! # A rational Chern class on a compact pullback

A line and a continuous evaluation on a compact Hausdorff space determine a class
with the stated restrictions along smooth projective algebraic pullbacks. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeLean.Adapters HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Library.ChernWhitney

/-- One rational degree-two class on the compact space restricts to the analytic
Chern class along every algebraic pullback with the stated factorization.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §7.1.3, p. 162
(checked against source); the comparison is the class component of `LineChernAnalytification`. -/
theorem exists_rationalChernClass_on_compact_pullback
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {Z : Over (Spec ↧ℂ)} (L : Line Z.left) (a : C(T, ComplexPoint Z)) :
    ∃ c : Cohomology ℚ (TopCat.of T) 2,
      ∀ (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom]
        [IsProjective Y.hom] (f : Y ⟶ Z) (j : C(ComplexPoint Y, T)),
        (∀ y, a (j y) = Point.map f y) →
        cohomologyMap ℚ 2 (TopCat.ofHom j) c =
          cupComparison Y 2 (rationalChernClass Y (framePicardMap Y
            (analyticLineClass Y (AnalyticPullback.analytifiedLine Y
              (L.pullback f.left))))) :=
  LineChernAnalytificationStepsProofs.exists_rationalChernClass_on_compact_pullback_aux L a

#print axioms exists_rationalChernClass_on_compact_pullback

end HodgeLean.Foundations.Library.ChernWhitney
