module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameExtensionTransport
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameExtensionComparison

@[expose] public section

/-! # Generator lifts transported through analytic module isomorphisms -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The local lift adjusted by the actual frame-isomorphism section. -/
def transportedLiftLocal {L M : AnalyticLine X} (G : FrameExtension M)
    (h : L.module ≅ M.module) (x y : ComplexPoint X) :
    G.middle.obj.obj (Opposite.op (frameOpen L x ⊓ frameOpen M y)) :=
  G.inclusion.hom.app _ (frameIsoSection h x y _ inf_le_left inf_le_right) +
    G.middle.obj.map (homOfLE inf_le_right).op (G.lift y)

/-- Successive restrictions in a supplied middle sheaf equal restriction along their composite. -/
theorem supplied_map_comp {M : AnalyticLine X} (G : FrameExtension M)
    {U V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (h : V ≤ U) (k : W ≤ V) (a : G.middle.obj.obj (Opposite.op U)) :
    G.middle.obj.map (homOfLE k).op (G.middle.obj.map (homOfLE h).op a) =
      G.middle.obj.map (homOfLE (k.trans h)).op a := by
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

/-- Adjusted local generator lifts restrict through the actual sheaf maps. -/
theorem transportedLiftLocal_restrict {L M : AnalyticLine X} (G : FrameExtension M)
    (h : L.module ≅ M.module) (x y : ComplexPoint X)
    (V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (k : V ≤ frameOpen L x ⊓ frameOpen M y) :
    G.middle.obj.map (homOfLE k).op (transportedLiftLocal G h x y) =
      G.inclusion.hom.app (Opposite.op V)
        (frameIsoSection h x y V (k.trans inf_le_left) (k.trans inf_le_right)) +
      G.middle.obj.map (homOfLE (k.trans inf_le_right)).op (G.lift y) := by
  dsimp only [transportedLiftLocal]
  rw [map_add, ← NatTrans.naturality_apply G.inclusion.hom (homOfLE k).op,
    frameIsoSection_restrict, supplied_map_comp]

/-- The adjusted lifts agree on intersections of target-line frame charts. -/
theorem transportedLiftLocal_compatible {L M : AnalyticLine X} (G : FrameExtension M)
    (h : L.module ≅ M.module) (x : ComplexPoint X) :
    TopCat.Presheaf.IsCompatible G.middle.obj
      (fun y : ComplexPoint X ↦ frameOpen L x ⊓ frameOpen M y)
      (transportedLiftLocal G h x) := by
  intro y z
  let V := (frameOpen L x ⊓ frameOpen M y) ⊓ (frameOpen L x ⊓ frameOpen M z)
  have hx : V ≤ frameOpen L x := inf_le_left.trans inf_le_left
  have hy : V ≤ frameOpen M y := inf_le_left.trans inf_le_right
  have hz : V ≤ frameOpen M z := inf_le_right.trans inf_le_right
  change G.middle.obj.map (homOfLE (inf_le_left : V ≤ frameOpen L x ⊓ frameOpen M y)).op
      (transportedLiftLocal G h x y) =
    G.middle.obj.map (homOfLE (inf_le_right : V ≤ frameOpen L x ⊓ frameOpen M z)).op
      (transportedLiftLocal G h x z)
  rw [transportedLiftLocal_restrict, transportedLiftLocal_restrict]
  have hh := G.overlap_coordinates y z V hy hz (1 : ℤ) (frameIsoSection h x y V hx hy)
  simp only [one_zsmul] at hh
  change G.inclusion.hom.app (Opposite.op V) (frameIsoSection h x y V hx hy) +
      G.middle.obj.map (homOfLE hy).op (G.lift y) =
    G.inclusion.hom.app (Opposite.op V)
      (frameIsoSection h x y V hx hy + transitionSection M y z V hy hz) +
      G.middle.obj.map (homOfLE hz).op (G.lift z) at hh
  rw [frameIsoSection_comp_right] at hh
  exact hh

/-- The adjusted local lifts glue uniquely on every source-line frame neighbourhood. -/
theorem transportedLift_glue {L M : AnalyticLine X} (G : FrameExtension M)
    (h : L.module ≅ M.module) (x : ComplexPoint X) :
    ∃! s : G.middle.obj.obj (Opposite.op (frameOpen L x)), ∀ y : ComplexPoint X,
      G.middle.obj.map (homOfLE (inf_le_left : frameOpen L x ⊓ frameOpen M y ≤ frameOpen L x)).op s =
        transportedLiftLocal G h x y := by
  exact G.middle.existsUnique_gluing' (fun y : ComplexPoint X ↦ frameOpen L x ⊓ frameOpen M y)
    (frameOpen L x) (fun _ ↦ homOfLE inf_le_left) (frameIntersections_cover M (frameOpen L x))
    (transportedLiftLocal G h x) (transportedLiftLocal_compatible G h x)

/-- The transported generator section on a source-line frame neighbourhood. -/
def transportedLift {L M : AnalyticLine X} (G : FrameExtension M)
    (h : L.module ≅ M.module) (x : ComplexPoint X) :
    G.middle.obj.obj (Opposite.op (frameOpen L x)) :=
  (transportedLift_glue G h x).choose

/-- The transported generator has the prescribed local adjusted value on every target frame. -/
theorem transportedLift_on {L M : AnalyticLine X} (G : FrameExtension M)
    (h : L.module ≅ M.module) (x y : ComplexPoint X) :
    G.middle.obj.map (homOfLE (inf_le_left : frameOpen L x ⊓ frameOpen M y ≤ frameOpen L x)).op
        (transportedLift G h x) = transportedLiftLocal G h x y :=
  (transportedLift_glue G h x).choose_spec.1 y

/-- The local adjusted generator has the fixed integer generator as projection. -/
theorem transportedLiftLocal_projection {L M : AnalyticLine X} (G : FrameExtension M)
    (h : L.module ≅ M.module) (x y : ComplexPoint X) :
    G.projection.hom.app (Opposite.op (frameOpen L x ⊓ frameOpen M y))
        (transportedLiftLocal G h x y) =
      (toSheafify (site X) (constantIntegers X)).app
        (Opposite.op (frameOpen L x ⊓ frameOpen M y)) ⟨1⟩ := by
  rw [transportedLiftLocal, map_add, supplied_zero_apply, zero_add]
  exact suppliedProjection_lift G y _ inf_le_right

/-- The glued transported lift maps to the fixed integer generator on its source frame. -/
theorem transportedLift_projection {L M : AnalyticLine X} (G : FrameExtension M)
    (h : L.module ≅ M.module) (x : ComplexPoint X) :
    G.projection.hom.app (Opposite.op (frameOpen L x)) (transportedLift G h x) =
      (toSheafify (site X) (constantIntegers X)).app (Opposite.op (frameOpen L x)) ⟨1⟩ := by
  apply TopCat.Sheaf.eq_of_locally_eq' ((sheafifyFunctor X).obj (constantIntegers X))
    (fun y : ComplexPoint X ↦ frameOpen L x ⊓ frameOpen M y) (frameOpen L x)
    (fun _ ↦ homOfLE inf_le_left) (frameIntersections_cover M (frameOpen L x))
  intro y
  calc
    _ = G.projection.hom.app (Opposite.op (frameOpen L x ⊓ frameOpen M y))
        (G.middle.obj.map (homOfLE inf_le_left).op (transportedLift G h x)) :=
      (NatTrans.naturality_apply G.projection.hom (homOfLE inf_le_left).op
        (transportedLift G h x)).symm
    _ = (toSheafify (site X) (constantIntegers X)).app
        (Opposite.op (frameOpen L x ⊓ frameOpen M y)) ⟨1⟩ := by
      rw [transportedLift_on]
      exact transportedLiftLocal_projection G h x y
    _ = _ := NatTrans.naturality_apply (toSheafify (site X) (constantIntegers X))
      (homOfLE inf_le_left).op (⟨1⟩ : ULift ℤ)

/-- The transported lift has its adjusted expression on every common subordinate open. -/
theorem transportedLift_restrict {L M : AnalyticLine X} (G : FrameExtension M)
    (h : L.module ≅ M.module) (x y : ComplexPoint X)
    (V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : V ≤ frameOpen L x) (hy : V ≤ frameOpen M y) :
    G.middle.obj.map (homOfLE hx).op (transportedLift G h x) =
      G.inclusion.hom.app (Opposite.op V) (frameIsoSection h x y V hx hy) +
        G.middle.obj.map (homOfLE hy).op (G.lift y) := by
  have heq : (homOfLE hx).op =
      (homOfLE (inf_le_left : frameOpen L x ⊓ frameOpen M y ≤ frameOpen L x)).op ≫
        (homOfLE (le_inf hx hy)).op := Subsingleton.elim _ _
  rw [heq, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply,
    transportedLift_on, transportedLiftLocal_restrict]

/-- Differences of transported generators are the source line's actual transition sections. -/
theorem transportedLift_overlap {L M : AnalyticLine X} (G : FrameExtension M)
    (h : L.module ≅ M.module) (x z : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hz : W ≤ frameOpen L z) :
    G.middle.obj.map (homOfLE hx).op (transportedLift G h x) -
        G.middle.obj.map (homOfLE hz).op (transportedLift G h z) =
      G.inclusion.hom.app (Opposite.op W) (transitionSection L x z W hx hz) := by
  apply TopCat.Sheaf.eq_of_locally_eq' G.middle
    (fun y : ComplexPoint X ↦ W ⊓ frameOpen M y) W (fun _ ↦ homOfLE inf_le_left)
    (frameIntersections_cover M W)
  intro y
  let V := W ⊓ frameOpen M y
  have hxV : V ≤ frameOpen L x := inf_le_left.trans hx
  have hzV : V ≤ frameOpen L z := inf_le_left.trans hz
  have hyV : V ≤ frameOpen M y := inf_le_right
  rw [map_sub, supplied_map_comp, supplied_map_comp,
    transportedLift_restrict G h x y V hxV hyV, transportedLift_restrict G h z y V hzV hyV]
  rw [← NatTrans.naturality_apply G.inclusion.hom (homOfLE inf_le_left).op,
    transitionSection_restrict, add_sub_add_right_eq_sub]
  have hh : frameIsoSection h x y V hxV hyV - frameIsoSection h z y V hzV hyV =
      transitionSection L x z V hxV hzV :=
    sub_eq_iff_eq_add.mpr (frameIsoSection_comp_left h x z y V hxV hzV hyV).symm
  have ht := congrArg (fun a : (kernelSheaf X).obj.obj (Opposite.op V) ↦
    G.inclusion.hom.app (Opposite.op V) a) hh
  rw [map_sub] at ht
  exact ht

/-- Transport the prescribed frame lifts while retaining the actual sheaf sequence. -/
def transportedExtension {L M : AnalyticLine X} (G : FrameExtension M)
    (h : L.module ≅ M.module) : FrameExtension L where
  middle := G.middle
  inclusion := G.inclusion
  projection := G.projection
  zero := G.zero
  exact := G.exact
  lift := transportedLift G h
  lift_generator := transportedLift_projection G h
  overlap := transportedLift_overlap G h

/-- Transport changes the prescribed local lifts and retains the actual Ext class. -/
theorem transportedExtension_picardClass {L M : AnalyticLine X} (G : FrameExtension M)
    (h : L.module ≅ M.module) : (transportedExtension G h).picardClass = G.picardClass := rfl

#print axioms transportedExtension
#print axioms transportedExtension_picardClass
#print axioms transportedLift_overlap
#print axioms transportedLift_restrict
#print axioms transportedLift_projection
#print axioms transportedLiftLocal_projection
#print axioms transportedLift_on
#print axioms transportedLift_glue
#print axioms transportedLiftLocal_compatible
#print axioms transportedLiftLocal_restrict
#print axioms supplied_map_comp
#print axioms transportedLiftLocal
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
