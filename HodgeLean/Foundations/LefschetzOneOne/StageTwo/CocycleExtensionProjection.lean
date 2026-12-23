module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CocycleExtensionGluing

/-! Integer projections of the gauge-corrected cocycle generators. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.CocycleExtension
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {c : Cocycle X} (F : CocycleExtension c)

/-- Gauge correction does not change the integer-generator image of a local lift.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem localLift_projection (x : ComplexPoint X) (i : c.I) :
    F.projection.hom.app (Opposite.op (frameOpen (Matching.line c) x ⊓ c.opens i))
        (localLift F x i) =
      UnitExtension.generator (frameOpen (Matching.line c) x ⊓ c.opens i) := by
  let W := frameOpen (Matching.line c) x ⊓ c.opens i
  have hz : F.projection.hom.app (Opposite.op W)
      (F.inclusion.hom.app (Opposite.op W)
        (Matching.gaugeSection c x i W inf_le_left inf_le_right)) = 0 := by
    exact congrArg (fun a => a.hom.app (Opposite.op W)
      (Matching.gaugeSection c x i W inf_le_left inf_le_right)) F.zero
  rw [localLift, map_add, hz, zero_add,
    NatTrans.naturality_apply F.projection.hom (homOfLE inf_le_right).op,
    F.lift_projection, UnitExtension.generator_restrict]

/-- The glued matching-frame generator has the fixed integer-generator image.
Source: Hartshorne, Algebraic Geometry, II.1, uniqueness of sheaf gluing. -/
theorem chosenLift_projection (x : ComplexPoint X) :
    F.projection.hom.app (Opposite.op (frameOpen (Matching.line c) x)) (chosenLift F x) =
      UnitExtension.generator (frameOpen (Matching.line c) x) := by
  apply TopCat.Sheaf.eq_of_locally_eq' (UnitExtension.integers X)
    (fun i : c.I => frameOpen (Matching.line c) x ⊓ c.opens i)
    _ (fun _ => homOfLE inf_le_left) (AnalyticDescent.frameIntersections_cover c _)
  intro i
  calc
    _ = F.projection.hom.app (Opposite.op (frameOpen (Matching.line c) x ⊓ c.opens i))
        (F.middle.obj.map (homOfLE inf_le_left).op (chosenLift F x)) :=
      (NatTrans.naturality_apply F.projection.hom (homOfLE inf_le_left).op _).symm
    _ = UnitExtension.generator (frameOpen (Matching.line c) x ⊓ c.opens i) := by
      rw [chosenLift_on]
      exact localLift_projection F x i
    _ = _ := (UnitExtension.generator_restrict inf_le_left).symm

#print axioms chosenLift_projection
#print axioms localLift_projection
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.CocycleExtension
