module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyRestrictionMaps
public import HodgeLean.Foundations.LefschetzOneOne.ModuleTransport
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SheafFrames

@[expose] public section

/-! # Actual analytic line data from algebraic line frames -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
namespace HodgeLean.Foundations.LefschetzOneOne
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

local instance analytifiedLineOverContinuous (U : X.left.Opens) :
    (Over.post (X := U) (Opens.map (analyticToZariski X))).IsContinuous
      ((Opens.grothendieckTopology X.left).over U)
      ((Opens.grothendieckTopology (TopCat.of (ComplexPoint X))).over
        ((Opens.map (analyticToZariski X)).obj U)) :=
  opensOverPostSiteContinuous (analyticToZariski X) U

/-- The actual pullback of an algebraic line carries its actual analytified local frames. -/
def analytifiedAlgebraicLine (L : Curves.Picard.LineBundles.Line X.left) : AnalyticLine X where
  module := (analytifyModules X).obj L.module
  trivial p := by
    obtain ⟨U, hp, ⟨e⟩⟩ := L.trivial p.underlying
    exact ⟨(Opens.map (analyticToZariski X)).obj U, hp,
      ⟨pullbackFrame (analyticToZariski X) (analytificationRingMap X) U
        (Curves.Picard.LineBundles.frameOver e)⟩⟩

#print axioms analytifiedAlgebraicLine
end HodgeLean.Foundations.LefschetzOneOne
