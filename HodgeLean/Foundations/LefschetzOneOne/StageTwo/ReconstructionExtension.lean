module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ReconstructionLifts
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameExtensionComparison
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardDefs

@[expose] public section

/-! # The prescribed frame extension of a reconstructed analytic line -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.Reconstruction
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {E : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))}
    {π : E ⟶ UnitExtension.integers X} [Epi π] (ι : kernelSheaf X ⟶ E)
    (hz : ι ≫ π = 0) (hex : (ShortComplex.mk ι π hz).ShortExact)
include hz hex

/-- The fixed projection kills every actual kernel section. -/
theorem zero_apply (U : Open X) (a : (kernelSheaf X).obj.obj (Opposite.op U)) :
    π.hom.app (Opposite.op U) (ι.hom.app (Opposite.op U) a) = 0 := by
  exact congrArg (fun f ↦ f.hom.app (Opposite.op U) a) hz

/-- Corrected local sections retain the fixed integer generator. -/
theorem localLift_projection (x y : ComplexPoint X) :
    π.hom.app _ (localLift ι hz hex x y) =
      UnitExtension.generator
        (frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π y) := by
  rw [localLift, map_add]
  calc
    _ = 0 + UnitExtension.generator
        (frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π y) :=
      congrArg₂ (· + ·) (zero_apply ι hz hex _ _)
        (UnitExtension.lift_projection π y _ inf_le_right)
    _ = _ := zero_add _

/-- The glued generator on a chosen line frame maps to the fixed integer generator. -/
theorem lift_projection (x : ComplexPoint X) :
    π.hom.app _ (lift ι hz hex x) =
      UnitExtension.generator (frameOpen (reconstructedLine ι hz hex) x) := by
  apply TopCat.Sheaf.eq_of_locally_eq' (UnitExtension.integers X)
    (fun y : ComplexPoint X ↦ frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π y)
    _ (fun _ ↦ homOfLE inf_le_left) (intersections_cover ι hz hex _)
  intro y
  calc
    _ = π.hom.app _ (E.obj.map (homOfLE inf_le_left).op (lift ι hz hex x)) :=
      (NatTrans.naturality_apply π.hom (homOfLE inf_le_left).op _).symm
    _ = UnitExtension.generator
        (frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π y) := by
      rw [lift_on]
      exact localLift_projection ι hz hex x y
    _ = _ := (UnitExtension.generator_restrict inf_le_left).symm

/-- The reconstructed generator has its corrected formula on every subordinate overlap. -/
theorem lift_restrict (x y : ComplexPoint X) (V : Open X)
    (hx : V ≤ frameOpen (reconstructedLine ι hz hex) x) (hy : V ≤ UnitExtension.liftOpen π y) :
    E.obj.map (homOfLE hx).op (lift ι hz hex x) =
      ι.hom.app (Opposite.op V) (Matching.gaugeSection (extensionCocycle ι hz hex) x y V hx hy) +
        E.obj.map (homOfLE hy).op (UnitExtension.lift π y) := by
  have heq : (homOfLE hx).op =
      (homOfLE (inf_le_left :
        frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π y ≤
          frameOpen (reconstructedLine ι hz hex) x)).op ≫ (homOfLE (le_inf hx hy)).op :=
    Subsingleton.elim _ _
  rw [heq, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, lift_on, localLift_restrict]

/-- The reconstructed generators have the prescribed differences on the actual chosen atlas. -/
theorem lift_overlap (x z : ComplexPoint X) (W : Open X)
    (hx : W ≤ frameOpen (reconstructedLine ι hz hex) x)
    (hz' : W ≤ frameOpen (reconstructedLine ι hz hex) z) :
    E.obj.map (homOfLE hx).op (lift ι hz hex x) -
        E.obj.map (homOfLE hz').op (lift ι hz hex z) =
      ι.hom.app (Opposite.op W) (transitionSection (reconstructedLine ι hz hex) x z W hx hz') := by
  apply TopCat.Sheaf.eq_of_locally_eq' E
    (fun y : ComplexPoint X ↦ W ⊓ UnitExtension.liftOpen π y) W (fun _ ↦ homOfLE inf_le_left)
    (intersections_cover ι hz hex W)
  intro y
  let V := W ⊓ UnitExtension.liftOpen π y
  have hxV : V ≤ frameOpen (reconstructedLine ι hz hex) x := inf_le_left.trans hx
  have hzV : V ≤ frameOpen (reconstructedLine ι hz hex) z := inf_le_left.trans hz'
  have hyV : V ≤ UnitExtension.liftOpen π y := inf_le_right
  rw [map_sub, map_comp ι hz hex, map_comp ι hz hex,
    lift_restrict ι hz hex x y V hxV hyV, lift_restrict ι hz hex z y V hzV hyV]
  rw [← NatTrans.naturality_apply ι.hom (homOfLE inf_le_left).op,
    transitionSection_restrict, add_sub_add_right_eq_sub]
  have hh : Matching.gaugeSection (extensionCocycle ι hz hex) x y V hxV hyV -
      Matching.gaugeSection (extensionCocycle ι hz hex) z y V hzV hyV =
      transitionSection (reconstructedLine ι hz hex) x z V hxV hzV :=
    sub_eq_iff_eq_add.mpr (Matching.gaugeSection_comp_left
      (extensionCocycle ι hz hex) x z y V hxV hzV hyV).symm
  have ht := congrArg (fun a : (kernelSheaf X).obj.obj (Opposite.op V) ↦
    ι.hom.app (Opposite.op V) a) hh
  rw [map_sub] at ht
  exact ht

/-- The original actual short exact sequence with generators prescribed by the reconstructed line. -/
def extension : FrameExtension (reconstructedLine ι hz hex) where
  middle := E
  inclusion := ι
  projection := π
  zero := hz
  exact := hex
  lift := lift ι hz hex
  lift_generator := lift_projection ι hz hex
  overlap := lift_overlap ι hz hex

/-- Reconstruction retains the Ext class of the original actual short exact sequence. -/
theorem extension_picardClass : (extension ι hz hex).picardClass =
    ShortComplex.ShortExact.extClass.{0} hex := rfl

/-- The specified class of the reconstructed line is the negative original extension class. -/
theorem framePicardMap_reconstructed :
    framePicardMap X (analyticLineClass X (reconstructedLine ι hz hex)) =
      -ShortComplex.ShortExact.extClass.{0} hex := by
  change -(Classical.choice (frameExtension_exists_aux (reconstructedLine ι hz hex))).picardClass = _
  rw [SplitFrame.picardClass_eq_same_line
    (Classical.choice (frameExtension_exists_aux (reconstructedLine ι hz hex))) (extension ι hz hex)]
  rfl

#print axioms lift_projection
#print axioms lift_restrict
#print axioms lift_overlap
#print axioms extension
#print axioms framePicardMap_reconstructed
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.Reconstruction
