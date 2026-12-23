module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitExtensionLifts

@[expose] public section

/-! # Holomorphic unit coordinates of differences between local extension lifts -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitExtension
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {E : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))}
    {π : E ⟶ integers X} [Epi π] (ι : kernelSheaf X ⟶ E)
    (hz : ι ≫ π = 0) (hex : (ShortComplex.mk ι π hz).ShortExact)
include hz hex

/-- The kernel inclusion of the actual short exact extension is injective on sections. -/
theorem inclusion_injective (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) :
    Function.Injective (ι.hom.app (Opposite.op U)) := by
  haveI : Mono ι := hex.mono_f
  haveI : Mono ι.hom := CategoryTheory.presheaf_mono_of_mono _ _ ι
  exact AddCommGrpCat.injective_of_mono _

/-- Differences of local generator lifts have unique actual kernel coordinates. -/
theorem difference_exists (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ liftOpen π x) (hy : W ≤ liftOpen π y) :
    ∃! a : (kernelSheaf X).obj.obj (Opposite.op W),
      ι.hom.app (Opposite.op W) a =
        E.obj.map (homOfLE hx).op (lift π x) - E.obj.map (homOfLE hy).op (lift π y) := by
  obtain ⟨a, ha⟩ := TopCat.Sheaf.sections_exact_of_left_exact hex.exact hex.mono_f
    (E.obj.map (homOfLE hx).op (lift π x) - E.obj.map (homOfLE hy).op (lift π y))
    (by rw [map_sub, lift_projection, lift_projection, sub_self])
  exact ⟨a, ha, fun b hb ↦ inclusion_injective ι hz hex W (hb.trans ha.symm)⟩

/-- The holomorphic-unit section determined by two chosen integer lifts. -/
def difference (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ liftOpen π x) (hy : W ≤ liftOpen π y) :
    (kernelSheaf X).obj.obj (Opposite.op W) :=
  (difference_exists ι hz hex x y W hx hy).choose

/-- The difference coordinate maps to the actual difference of the retained lift sections. -/
theorem difference_inclusion (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ liftOpen π x) (hy : W ≤ liftOpen π y) :
    ι.hom.app (Opposite.op W) (difference ι hz hex x y W hx hy) =
      E.obj.map (homOfLE hx).op (lift π x) - E.obj.map (homOfLE hy).op (lift π y) :=
  (difference_exists ι hz hex x y W hx hy).choose_spec.1

/-- The actual kernel differences commute with restriction to subordinate analytic opens. -/
theorem difference_restrict (x y : ComplexPoint X)
    {V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (hx : W ≤ liftOpen π x) (hy : W ≤ liftOpen π y) (k : V ≤ W) :
    (kernelSheaf X).obj.map (homOfLE k).op (difference ι hz hex x y W hx hy) =
      difference ι hz hex x y V (k.trans hx) (k.trans hy) := by
  apply inclusion_injective ι hz hex V
  rw [NatTrans.naturality_apply, difference_inclusion, map_sub, difference_inclusion]
  congr 1 <;> rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp] <;> rfl

/-- The lift differences satisfy the additive triple-overlap identity. -/
theorem difference_add (x y z : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ liftOpen π x) (hy : W ≤ liftOpen π y) (hz' : W ≤ liftOpen π z) :
    difference ι hz hex x y W hx hy + difference ι hz hex y z W hy hz' =
      difference ι hz hex x z W hx hz' := by
  apply inclusion_injective ι hz hex W
  rw [map_add, difference_inclusion, difference_inclusion, difference_inclusion]
  abel

/-- A local lift has zero difference from itself. -/
theorem difference_self (x : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (hx : W ≤ liftOpen π x) :
    difference ι hz hex x x W hx hx = 0 := by
  apply inclusion_injective ι hz hex W
  rw [difference_inclusion, map_zero, sub_self]

#print axioms inclusion_injective
#print axioms difference_exists
#print axioms difference_inclusion
#print axioms difference_restrict
#print axioms difference_add
#print axioms difference_self
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitExtension
