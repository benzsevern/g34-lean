module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrameSheaf

@[expose] public section

/-! # Prescribed local lifts in the sheafified frame sequence -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The frame generator mapped into the actual middle sheaf. -/
def sheafLift (L : AnalyticLine X) (x : ComplexPoint X) :
    (middleSheaf L).obj.obj (Opposite.op (frameOpen L x)) :=
  (toSheafify (site X) (presheaf L)).app (Opposite.op (frameOpen L x)) (localGenerator L x)

/-- The sheafified local lift has exactly the fixed constant integer generator as image. -/
theorem sheafLift_generator (L : AnalyticLine X) (x : ComplexPoint X) :
    (sheafProjection L).hom.app (Opposite.op (frameOpen L x)) (sheafLift L x) =
      (toSheafify (site X) (constantIntegers X)).app (Opposite.op (frameOpen L x)) ⟨1⟩ := by
  exact congrArg (fun f : presheaf L ⟶ sheafify (site X) (constantIntegers X) ↦
    f.app (Opposite.op (frameOpen L x)) (localGenerator L x)) (sheafProjection_hom_fac L)

/-- The sheafified generator differences retain the prescribed transition sections. -/
theorem sheafLift_overlap (L : AnalyticLine X) (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y) :
    (middleSheaf L).obj.map (homOfLE hx).op (sheafLift L x) -
        (middleSheaf L).obj.map (homOfLE hy).op (sheafLift L y) =
      (sheafInclusion L).hom.app (Opposite.op W) (transitionSection L x y W hx hy) := by
  dsimp only [sheafLift, middleSheaf]
  rw [← NatTrans.naturality_apply (toSheafify (site X) (presheaf L)) (homOfLE hx).op,
    ← NatTrans.naturality_apply (toSheafify (site X) (presheaf L)) (homOfLE hy).op,
    ← map_sub]
  change (toSheafify (site X) (presheaf L)).app (Opposite.op W)
      (restrict L hx (localGenerator L x) - restrict L hy (localGenerator L y)) = _
  rw [localGenerator_overlap, sheafInclusion_hom]
  rfl

/-- The actual frame-prescribed sheaf extension assembled from compatible local coordinates. -/
def extension (L : AnalyticLine X) : FrameExtension L where
  middle := middleSheaf L
  inclusion := sheafInclusion L
  projection := sheafProjection L
  zero := sheafInclusion_projection L
  exact := sheafComplex_shortExact L
  lift := sheafLift L
  lift_generator := sheafLift_generator L
  overlap := sheafLift_overlap L

#print axioms extension
#print axioms sheafLift_overlap
#print axioms sheafLift_generator
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
