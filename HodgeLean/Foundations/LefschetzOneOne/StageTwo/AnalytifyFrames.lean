module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyRestrictionMaps
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SheafFrames

@[expose] public section

/-! # Actual analytic frames of an algebraic line's module pullback -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback

/-- The fixed module analytification equipped with frames pulled back from algebraic frame opens. -/
def analytifiedLine (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left) : AnalyticLine X where
  module := (analytifyModules X).obj L.module
  trivial x := by
    obtain ⟨U, hU, he⟩ := L.trivial x.underlying
    obtain ⟨e⟩ := he
    refine ⟨(TopologicalSpace.Opens.map (analyticToZariski X)).obj U, ?_, ?_⟩
    · exact hU
    · exact ⟨pullbackFrame (analyticToZariski X) (analytificationRingMap X) U (frameOver e)⟩

#print axioms analytifiedLine
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
