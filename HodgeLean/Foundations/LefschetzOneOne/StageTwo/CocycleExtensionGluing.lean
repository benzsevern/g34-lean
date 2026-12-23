module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CocycleExtensionLifts
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramedMatchingIso

/-! Gluing supplied cocycle generators on the matching line's chosen frame opens. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.CocycleExtension
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {c : Cocycle X} (F : CocycleExtension c)

/-- The supplied cocycle differences make the gauge-corrected generators compatible.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem localLift_compatible (x : ComplexPoint X) :
    TopCat.Presheaf.IsCompatible F.middle.obj
      (fun i : c.I => frameOpen (Matching.line c) x ⊓ c.opens i) (localLift F x) := by
  intro i j
  let W := (frameOpen (Matching.line c) x ⊓ c.opens i) ⊓
    (frameOpen (Matching.line c) x ⊓ c.opens j)
  have hx : W ≤ frameOpen (Matching.line c) x := inf_le_left.trans inf_le_left
  have hi : W ≤ c.opens i := inf_le_left.trans inf_le_right
  have hj : W ≤ c.opens j := inf_le_right.trans inf_le_right
  change F.middle.obj.map (homOfLE (inf_le_left : W ≤ _)).op (localLift F x i) =
    F.middle.obj.map (homOfLE (inf_le_right : W ≤ _)).op (localLift F x j)
  rw [localLift_restrict, localLift_restrict]
  have h := F.lift_change i j W hi hj (Matching.gaugeSection c x i W hx hi)
  rw [Matching.gaugeSection_comp_right] at h
  exact h

/-- The corrected cocycle generators glue uniquely on each chosen matching-line frame open.
Source: Hartshorne, Algebraic Geometry, II.1, gluing in a sheaf. -/
theorem lift_glue (x : ComplexPoint X) :
    ∃! s : F.middle.obj.obj (Opposite.op (frameOpen (Matching.line c) x)),
      ∀ i : c.I, F.middle.obj.map (homOfLE (inf_le_left :
        frameOpen (Matching.line c) x ⊓ c.opens i ≤ frameOpen (Matching.line c) x)).op s =
          localLift F x i := by
  exact F.middle.existsUnique_gluing'
    (fun i : c.I => frameOpen (Matching.line c) x ⊓ c.opens i)
    _ (fun _ => homOfLE inf_le_left)
    (AnalyticDescent.frameIntersections_cover c _) (localLift F x) (localLift_compatible F x)

/-- The actual glued generator retained on a chosen matching-line frame open.
Source: Hartshorne, Algebraic Geometry, II.1, gluing in a sheaf. -/
def chosenLift (x : ComplexPoint X) :
    F.middle.obj.obj (Opposite.op (frameOpen (Matching.line c) x)) :=
  (lift_glue F x).choose

/-- The glued generator restricts to its actual gauge-corrected chart generator.
Source: Hartshorne, Algebraic Geometry, II.1, uniqueness of sheaf gluing. -/
theorem chosenLift_on (x : ComplexPoint X) (i : c.I) :
    F.middle.obj.map (homOfLE (inf_le_left :
      frameOpen (Matching.line c) x ⊓ c.opens i ≤ frameOpen (Matching.line c) x)).op
        (chosenLift F x) = localLift F x i :=
  (lift_glue F x).choose_spec.1 i

/-- The glued generator has its corrected chart expression on every common subordinate open.
Source: Hartshorne, Algebraic Geometry, II.1, restriction of a glued sheaf section. -/
theorem chosenLift_restrict (x : ComplexPoint X) (i : c.I) (W : Open X)
    (hx : W ≤ frameOpen (Matching.line c) x) (hi : W ≤ c.opens i) :
    F.middle.obj.map (homOfLE hx).op (chosenLift F x) =
      F.inclusion.hom.app (Opposite.op W) (Matching.gaugeSection c x i W hx hi) +
        F.middle.obj.map (homOfLE hi).op (F.lift i) := by
  have heq : (homOfLE hx).op =
      (homOfLE (inf_le_left : frameOpen (Matching.line c) x ⊓ c.opens i ≤
        frameOpen (Matching.line c) x)).op ≫ (homOfLE (le_inf hx hi)).op :=
    Subsingleton.elim _ _
  rw [heq, Functor.map_comp, ConcreteCategory.comp_apply, chosenLift_on, localLift_restrict]

#print axioms chosenLift_restrict
#print axioms chosenLift_on
#print axioms lift_glue
#print axioms localLift_compatible
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.CocycleExtension
