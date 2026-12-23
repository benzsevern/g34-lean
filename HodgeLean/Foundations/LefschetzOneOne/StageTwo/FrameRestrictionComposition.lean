module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.Frames

/-! Composition of the actual analytic frame restriction maps. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Restricting an actual frame twice gives its restriction along the composite inclusion.
Source: Hartshorne, Algebraic Geometry, II.1, restriction of sheaf-module trivializations. -/
theorem restrictFrame_trans {L : AnalyticLine X}
    {U V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e : Frame L U) (h : V ≤ U) (k : W ≤ V) :
    restrictFrame (homOfLE k) (restrictFrame (homOfLE h) e) =
      restrictFrame (homOfLE (k.trans h)) e := by
  apply Iso.ext
  ext Z s
  rfl

#print axioms restrictFrame_trans
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
