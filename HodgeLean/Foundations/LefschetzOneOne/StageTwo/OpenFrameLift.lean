module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenFrameGauge

@[expose] public section

/-! Generator sections of actual frame extensions on any framed open. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {L : AnalyticLine X}
variable {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}

/-- The actual atlas lift adjusted by coordinates of a supplied open frame.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def openFrameLiftLocal (F : FrameExtension L) (e : Frame L U) (y : ComplexPoint X) :
    F.middle.obj.obj (Opposite.op (U ⊓ frameOpen L y)) :=
  F.inclusion.hom.app _ (openFrameSection e y _ inf_le_left inf_le_right) +
    F.middle.obj.map (homOfLE inf_le_right).op (F.lift y)

/-- The adjusted atlas lift has its specified expression on each smaller open.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameLiftLocal_restrict (F : FrameExtension L) (e : Frame L U)
    (y : ComplexPoint X) (V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (k : V ≤ U ⊓ frameOpen L y) :
    F.middle.obj.map (homOfLE k).op (openFrameLiftLocal F e y) =
      F.inclusion.hom.app (Opposite.op V)
        (openFrameSection e y V (k.trans inf_le_left) (k.trans inf_le_right)) +
      F.middle.obj.map (homOfLE (k.trans inf_le_right)).op (F.lift y) := by
  dsimp only [openFrameLiftLocal]
  rw [map_add, ← NatTrans.naturality_apply F.inclusion.hom (homOfLE k).op,
    openFrameSection_restrict, supplied_map_comp]

/-- The supplied frame makes the adjusted atlas generators agree on intersections.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameLiftLocal_compatible (F : FrameExtension L) (e : Frame L U) :
    TopCat.Presheaf.IsCompatible F.middle.obj
      (fun y : ComplexPoint X => U ⊓ frameOpen L y) (openFrameLiftLocal F e) := by
  intro y z
  let V := (U ⊓ frameOpen L y) ⊓ (U ⊓ frameOpen L z)
  have hU : V ≤ U := inf_le_left.trans inf_le_left
  have hy : V ≤ frameOpen L y := inf_le_left.trans inf_le_right
  have hz : V ≤ frameOpen L z := inf_le_right.trans inf_le_right
  change F.middle.obj.map (homOfLE (inf_le_left : V ≤ U ⊓ frameOpen L y)).op
      (openFrameLiftLocal F e y) =
    F.middle.obj.map (homOfLE (inf_le_right : V ≤ U ⊓ frameOpen L z)).op
      (openFrameLiftLocal F e z)
  rw [openFrameLiftLocal_restrict, openFrameLiftLocal_restrict]
  have hh := F.overlap_coordinates y z V hy hz (1 : ℤ) (openFrameSection e y V hU hy)
  simp only [one_zsmul] at hh
  change F.inclusion.hom.app (Opposite.op V) (openFrameSection e y V hU hy) +
      F.middle.obj.map (homOfLE hy).op (F.lift y) =
    F.inclusion.hom.app (Opposite.op V)
      (openFrameSection e y V hU hy + transitionSection L y z V hy hz) +
      F.middle.obj.map (homOfLE hz).op (F.lift z) at hh
  rw [openFrameSection_comp] at hh
  exact hh

/-- Every specified open frame gives a unique glued adjusted generator of the actual extension.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameLift_glue (F : FrameExtension L) (e : Frame L U) :
    ∃! s : F.middle.obj.obj (Opposite.op U), ∀ y : ComplexPoint X,
      F.middle.obj.map (homOfLE (inf_le_left : U ⊓ frameOpen L y ≤ U)).op s =
        openFrameLiftLocal F e y := by
  exact F.middle.existsUnique_gluing' (fun y : ComplexPoint X => U ⊓ frameOpen L y)
    U (fun _ => homOfLE inf_le_left) (frameIntersections_cover L U)
    (openFrameLiftLocal F e) (openFrameLiftLocal_compatible F e)

/-- The generator retained by the actual supplied frame on its open.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def openFrameLift (F : FrameExtension L) (e : Frame L U) :
    F.middle.obj.obj (Opposite.op U) := (openFrameLift_glue F e).choose

/-- The glued generator restricts to the original adjusted atlas values.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameLift_on (F : FrameExtension L) (e : Frame L U) (y : ComplexPoint X) :
    F.middle.obj.map (homOfLE (inf_le_left : U ⊓ frameOpen L y ≤ U)).op
      (openFrameLift F e) = openFrameLiftLocal F e y :=
  (openFrameLift_glue F e).choose_spec.1 y

/-- Every adjusted local generator has the literal integer generator as image.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameLiftLocal_projection (F : FrameExtension L) (e : Frame L U)
    (y : ComplexPoint X) :
    F.projection.hom.app (Opposite.op (U ⊓ frameOpen L y)) (openFrameLiftLocal F e y) =
      (toSheafify (site X) (constantIntegers X)).app (Opposite.op (U ⊓ frameOpen L y)) ⟨1⟩ := by
  rw [openFrameLiftLocal, map_add, supplied_zero_apply, zero_add]
  exact suppliedProjection_lift F y _ inf_le_right

/-- The glued generator on any framed open retains the literal integer image.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameLift_projection (F : FrameExtension L) (e : Frame L U) :
    F.projection.hom.app (Opposite.op U) (openFrameLift F e) =
      (toSheafify (site X) (constantIntegers X)).app (Opposite.op U) ⟨1⟩ := by
  apply TopCat.Sheaf.eq_of_locally_eq' ((sheafifyFunctor X).obj (constantIntegers X))
    (fun y : ComplexPoint X => U ⊓ frameOpen L y) U
    (fun _ => homOfLE inf_le_left) (frameIntersections_cover L U)
  intro y
  calc
    _ = F.projection.hom.app (Opposite.op (U ⊓ frameOpen L y))
        (F.middle.obj.map (homOfLE inf_le_left).op (openFrameLift F e)) :=
      (NatTrans.naturality_apply F.projection.hom (homOfLE inf_le_left).op
        (openFrameLift F e)).symm
    _ = (toSheafify (site X) (constantIntegers X)).app
        (Opposite.op (U ⊓ frameOpen L y)) ⟨1⟩ := by
      rw [openFrameLift_on]
      exact openFrameLiftLocal_projection F e y
    _ = _ := NatTrans.naturality_apply (toSheafify (site X) (constantIntegers X))
      (homOfLE inf_le_left).op (⟨1⟩ : ULift ℤ)

#print axioms openFrameLift_glue
#print axioms openFrameLift_projection
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
