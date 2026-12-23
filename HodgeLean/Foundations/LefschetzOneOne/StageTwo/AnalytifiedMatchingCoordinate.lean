module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedMatchingSections
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AlgebraicMatchingFrameOver

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluation commutes with reading a matching coordinate on a contained chart.
Source: Serre, GAGA, §2, naturality of the structure-sheaf morphism. -/
theorem evaluatedMatchingSection_coordinate
    (c : Curves.Picard.LineBundles.Cocycle X.left) (i : c.I)
    (U : X.left.Opens) (h : U ≤ c.opens i)
    (s : Curves.Picard.LineBundles.Matching c U) :
    Matching.coordinate i
        (((TopologicalSpace.Opens.map (analyticToZariski X)).map (homOfLE h)).le)
        (evaluatedMatchingSection X c U s) =
      (analytificationRingMap X).hom.app (Opposite.op U)
        (Curves.Picard.LineBundles.Matching.coordinate i h s) := by
  exact (analytifySection_restrict X (le_inf le_rfl h) (s.value i)).symm

#print axioms evaluatedMatchingSection_coordinate
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
