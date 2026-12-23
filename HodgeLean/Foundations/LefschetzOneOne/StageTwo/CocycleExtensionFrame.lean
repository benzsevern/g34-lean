module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CocycleExtensionProjection
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardExtensionValue

/-! Frame extensions on the actual matching line from supplied cocycle generators. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.CocycleExtension
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {c : Cocycle X} (F : CocycleExtension c)

/-- The glued generators have the actual chosen matching-line transition differences.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem chosenLift_overlap (x y : ComplexPoint X) (W : Open X)
    (hx : W ≤ frameOpen (Matching.line c) x) (hy : W ≤ frameOpen (Matching.line c) y) :
    F.middle.obj.map (homOfLE hx).op (chosenLift F x) -
      F.middle.obj.map (homOfLE hy).op (chosenLift F y) =
        F.inclusion.hom.app (Opposite.op W) (transitionSection (Matching.line c) x y W hx hy) := by
  apply TopCat.Sheaf.eq_of_locally_eq' F.middle (fun i : c.I => W ⊓ c.opens i) W
    (fun _ => homOfLE inf_le_left) (AnalyticDescent.frameIntersections_cover c W)
  intro i
  let V := W ⊓ c.opens i
  have hxV : V ≤ frameOpen (Matching.line c) x := inf_le_left.trans hx
  have hyV : V ≤ frameOpen (Matching.line c) y := inf_le_left.trans hy
  have hiV : V ≤ c.opens i := inf_le_right
  rw [map_sub, map_comp F, map_comp F,
    chosenLift_restrict F x i V hxV hiV, chosenLift_restrict F y i V hyV hiV]
  rw [← NatTrans.naturality_apply F.inclusion.hom (homOfLE inf_le_left).op,
    transitionSection_restrict, add_sub_add_right_eq_sub]
  have hh : Matching.gaugeSection c x i V hxV hiV - Matching.gaugeSection c y i V hyV hiV =
      transitionSection (Matching.line c) x y V hxV hyV :=
    sub_eq_iff_eq_add.mpr (Matching.gaugeSection_comp_left c x y i V hxV hyV hiV).symm
  have ht := congrArg (fun a : (kernelSheaf X).obj.obj (Opposite.op V) =>
    F.inclusion.hom.app (Opposite.op V) a) hh
  rw [map_sub] at ht
  exact ht

/-- The supplied actual extension, with its generators transported to the matching line's chosen frames.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def frameExtension : FrameExtension (Matching.line c) where
  middle := F.middle
  inclusion := F.inclusion
  projection := F.projection
  zero := F.zero
  exact := F.exact
  lift := chosenLift F
  lift_generator := chosenLift_projection F
  overlap := chosenLift_overlap F

/-- The specified matching-line frame class is the negative class of the supplied actual cocycle extension.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem framePicardMap_eq :
    framePicardMap X (analyticLineClass X (Matching.line c)) =
      -ShortComplex.ShortExact.extClass.{0} F.exact :=
  framePicardMap_eq_neg_extension X (Matching.line c) (frameExtension F)

#print axioms framePicardMap_eq
#print axioms chosenLift_overlap
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.CocycleExtension
