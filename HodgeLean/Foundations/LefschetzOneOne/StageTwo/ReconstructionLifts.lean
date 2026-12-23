module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticMatchingGauge

@[expose] public section

/-! # Generator lifts for the line reconstructed from an analytic unit extension -/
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

/-- The actual analytic line glued from the extension's holomorphic-unit differences. -/
abbrev reconstructedLine := Matching.line (extensionCocycle ι hz hex)

/-- Restrictions of chosen lift sections obey the affine kernel-coordinate change. -/
theorem lift_change (y z : ComplexPoint X) (W : Open X)
    (hy : W ≤ UnitExtension.liftOpen π y) (hz' : W ≤ UnitExtension.liftOpen π z)
    (a : (kernelSheaf X).obj.obj (Opposite.op W)) :
    ι.hom.app (Opposite.op W) a + E.obj.map (homOfLE hy).op (UnitExtension.lift π y) =
      ι.hom.app (Opposite.op W) (a + UnitExtension.difference ι hz hex y z W hy hz') +
      E.obj.map (homOfLE hz').op (UnitExtension.lift π z) := by
  rw [map_add, UnitExtension.difference_inclusion]
  abel

/-- Local lift corrected from an extension chart to the reconstructed line's chosen frame. -/
def localLift (x y : ComplexPoint X) :
    E.obj.obj (Opposite.op
      (frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π y)) :=
  ι.hom.app _ (Matching.gaugeSection (extensionCocycle ι hz hex) x y _ inf_le_left inf_le_right) +
    E.obj.map (homOfLE inf_le_right).op (UnitExtension.lift π y)

/-- Successive restrictions in the actual middle sheaf compose. -/
theorem map_comp {U V W : Open X} (h : V ≤ U) (k : W ≤ V)
    (s : E.obj.obj (Opposite.op U)) :
    E.obj.map (homOfLE k).op (E.obj.map (homOfLE h).op s) =
      E.obj.map (homOfLE (k.trans h)).op s := by
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

/-- The corrected local sections commute with restriction. -/
theorem localLift_restrict (x y : ComplexPoint X) (V : Open X)
    (k : V ≤ frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π y) :
    E.obj.map (homOfLE k).op (localLift ι hz hex x y) =
      ι.hom.app (Opposite.op V)
        (Matching.gaugeSection (extensionCocycle ι hz hex) x y V
          (k.trans inf_le_left) (k.trans inf_le_right)) +
      E.obj.map (homOfLE (k.trans inf_le_right)).op (UnitExtension.lift π y) := by
  dsimp only [localLift]
  rw [map_add]
  apply congrArg₂ (· + ·)
  · calc
      _ = ι.hom.app (Opposite.op V)
          ((kernelSheaf X).obj.map (homOfLE k).op
            (Matching.gaugeSection (extensionCocycle ι hz hex) x y _ inf_le_left inf_le_right)) :=
        (NatTrans.naturality_apply ι.hom (homOfLE k).op _).symm
      _ = _ := by rw [Matching.gaugeSection_restrict]
  · exact map_comp ι hz hex inf_le_right k (UnitExtension.lift π y)

/-- Corrected generator sections agree on intersections of extension charts. -/
theorem localLift_compatible (x : ComplexPoint X) :
    TopCat.Presheaf.IsCompatible E.obj
      (fun y : ComplexPoint X ↦ frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π y)
      (localLift ι hz hex x) := by
  intro y z
  let V := (frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π y) ⊓
    (frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π z)
  have hx : V ≤ frameOpen (reconstructedLine ι hz hex) x := inf_le_left.trans inf_le_left
  have hy : V ≤ UnitExtension.liftOpen π y := inf_le_left.trans inf_le_right
  have hz' : V ≤ UnitExtension.liftOpen π z := inf_le_right.trans inf_le_right
  change E.obj.map (homOfLE (inf_le_left : V ≤ _)).op (localLift ι hz hex x y) =
    E.obj.map (homOfLE (inf_le_right : V ≤ _)).op (localLift ι hz hex x z)
  rw [localLift_restrict, localLift_restrict]
  have h := lift_change ι hz hex y z V hy hz'
    (Matching.gaugeSection (extensionCocycle ι hz hex) x y V hx hy)
  change ι.hom.app (Opposite.op V) _ + _ =
    ι.hom.app (Opposite.op V)
      (Matching.gaugeSection (extensionCocycle ι hz hex) x y V hx hy +
        Matching.cocycleSection (extensionCocycle ι hz hex) y z V hy hz') + _ at h
  rw [Matching.gaugeSection_comp_right] at h
  exact h

/-- The extension lift neighbourhoods cover every subordinate analytic open. -/
theorem intersections_cover (U : Open X) :
    U ≤ ⨆ y : ComplexPoint X, U ⊓ UnitExtension.liftOpen π y := by
  intro z hz'
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hz', UnitExtension.mem_liftOpen π z⟩

/-- The corrected generator sections have a unique gluing on each chosen line frame open. -/
theorem lift_glue (x : ComplexPoint X) :
    ∃! s : E.obj.obj (Opposite.op (frameOpen (reconstructedLine ι hz hex) x)),
      ∀ y : ComplexPoint X, E.obj.map (homOfLE (inf_le_left :
        frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π y ≤
          frameOpen (reconstructedLine ι hz hex) x)).op s = localLift ι hz hex x y := by
  exact E.existsUnique_gluing'
    (fun y : ComplexPoint X ↦ frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π y)
    _ (fun _ ↦ homOfLE inf_le_left) (intersections_cover ι hz hex _)
    (localLift ι hz hex x) (localLift_compatible ι hz hex x)

/-- The glued generator section on the reconstructed line's chosen frame open. -/
def lift (x : ComplexPoint X) :
    E.obj.obj (Opposite.op (frameOpen (reconstructedLine ι hz hex) x)) :=
  (lift_glue ι hz hex x).choose

/-- The glued section restricts to the actual corrected extension-chart section. -/
theorem lift_on (x y : ComplexPoint X) :
    E.obj.map (homOfLE (inf_le_left :
      frameOpen (reconstructedLine ι hz hex) x ⊓ UnitExtension.liftOpen π y ≤
        frameOpen (reconstructedLine ι hz hex) x)).op (lift ι hz hex x) = localLift ι hz hex x y :=
  (lift_glue ι hz hex x).choose_spec.1 y

#print axioms lift_change
#print axioms localLift_restrict
#print axioms localLift_compatible
#print axioms lift_glue
#print axioms lift_on
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.Reconstruction
