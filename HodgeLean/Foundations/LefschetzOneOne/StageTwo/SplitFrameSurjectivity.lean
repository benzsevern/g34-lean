module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrameLifts
public import Mathlib.Topology.Sheaves.LocallySurjective

@[expose] public section

/-! # Local surjectivity of the integer coordinate projection -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Every constant integer section lifts after restriction to a frame neighbourhood. -/
theorem projection_locallySurjective (L : AnalyticLine X) :
    CategoryTheory.Presheaf.IsLocallySurjective
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) (projection L) := by
  apply (TopCat.Presheaf.isLocallySurjective_iff (projection L)).mpr
  intro U n x hx
  refine ⟨U ⊓ frameOpen L x, inf_le_left, ?_, hx, (L.trivial x).choose_spec.1⟩
  refine ⟨n.down • restrict L inf_le_right (localGenerator L x), ?_⟩
  change ULift.up (n.down • (1 : ℤ)) = n
  rw [zsmul_eq_mul, mul_one]
  cases n
  rfl

#print axioms projection_locallySurjective
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
