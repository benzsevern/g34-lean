module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CocycleExtensionData

/-! Correcting cocycle-cover generators to the matching line's chosen frames. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.CocycleExtension
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {c : Cocycle X} (F : CocycleExtension c)

/-- Adjust the supplied cocycle-chart generator by its actual matching-frame gauge section.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def localLift (x : ComplexPoint X) (i : c.I) :
    F.middle.obj.obj (Opposite.op (frameOpen (Matching.line c) x ⊓ c.opens i)) :=
  F.inclusion.hom.app _ (Matching.gaugeSection c x i _ inf_le_left inf_le_right) +
    F.middle.obj.map (homOfLE inf_le_right).op (F.lift i)

/-- The gauge-corrected generator has its literal formula on every subordinate open.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem localLift_restrict (x : ComplexPoint X) (i : c.I) (V : Open X)
    (k : V ≤ frameOpen (Matching.line c) x ⊓ c.opens i) :
    F.middle.obj.map (homOfLE k).op (localLift F x i) =
      F.inclusion.hom.app (Opposite.op V)
        (Matching.gaugeSection c x i V (k.trans inf_le_left) (k.trans inf_le_right)) +
      F.middle.obj.map (homOfLE (k.trans inf_le_right)).op (F.lift i) := by
  dsimp only [localLift]
  rw [map_add]
  apply congrArg₂ (· + ·)
  · rw [← NatTrans.naturality_apply F.inclusion.hom (homOfLE k).op,
      Matching.gaugeSection_restrict]
  · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

/-- Successive restrictions of actual extension sections compose along the open inclusions.
Source: Hartshorne, Algebraic Geometry, II.1, presheaf restriction. -/
theorem map_comp {U V W : Open X} (h : V ≤ U) (k : W ≤ V)
    (s : F.middle.obj.obj (Opposite.op U)) :
    F.middle.obj.map (homOfLE k).op (F.middle.obj.map (homOfLE h).op s) =
      F.middle.obj.map (homOfLE (k.trans h)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

#print axioms map_comp
#print axioms localLift_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.CocycleExtension
