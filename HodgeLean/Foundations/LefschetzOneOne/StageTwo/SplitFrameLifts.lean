module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrameMaps

@[expose] public section

/-! # Generator lifts in frame coordinate charts -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The typed kernel transition sections respect restriction. -/
theorem transitionSection_restrict (L : AnalyticLine X) (x y : ComplexPoint X)
    {V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y) (k : V ≤ W) :
    (kernelSheaf X).obj.map (homOfLE k).op (transitionSection L x y W hx hy) =
      transitionSection L x y V (k.trans hx) (k.trans hy) := by
  exact atlasTransition_additive_restrict L x y hx hy k

/-- The transition sections satisfy the additive triple-overlap equation. -/
theorem transitionSection_comp (L : AnalyticLine X) (x y z : ComplexPoint X)
    (V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : V ≤ frameOpen L x) (hy : V ≤ frameOpen L y) (hz : V ≤ frameOpen L z) :
    transitionSection L x y V hx hy + transitionSection L y z V hy hz =
      transitionSection L x z V hx hz := by
  change Additive.ofMul (atlasTransition L x y V hx hy * atlasTransition L y z V hy hz) =
    Additive.ofMul (atlasTransition L x z V hx hz)
  exact congrArg Additive.ofMul (atlasTransition_comp L x y z V hx hy hz)

/-- A frame gives a presheaf lift of the integer generator on its neighbourhood. -/
def localGenerator (L : AnalyticLine X) (x : ComplexPoint X) :
    sectionGroup L (frameOpen L x) :=
  ⟨(1, fun y ↦ transitionSection L x y (frameOpen L x ⊓ frameOpen L y)
      inf_le_left inf_le_right), by
    intro y z V hV hy hz
    change (kernelSheaf X).obj.map _ (transitionSection L x z _ _ _) =
      (kernelSheaf X).obj.map _ (transitionSection L x y _ _ _) +
        (1 : ℤ) • transitionSection L y z V hy hz
    rw [transitionSection_restrict, transitionSection_restrict, one_zsmul]
    exact (transitionSection_comp L x y z V hV hy hz).symm⟩

/-- The unit coordinate of a restricted generator is the restricted atlas transition. -/
theorem localGenerator_coordinate (L : AnalyticLine X) (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (hx : W ≤ frameOpen L x) :
    (restrict L hx (localGenerator L x)).1.2 y =
      transitionSection L x y (W ⊓ frameOpen L y) (inf_le_left.trans hx) inf_le_right := by
  exact transitionSection_restrict L x y inf_le_left inf_le_right (inf_le_inf hx le_rfl)

/-- Differences of the local generator lifts are the prescribed transition sections. -/
theorem localGenerator_overlap (L : AnalyticLine X) (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y) :
    restrict L hx (localGenerator L x) - restrict L hy (localGenerator L y) =
      inclusionSection L W (transitionSection L x y W hx hy) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext z
    change (restrict L hx (localGenerator L x)).1.2 z -
        (restrict L hy (localGenerator L y)).1.2 z =
      (kernelSheaf X).obj.map (homOfLE inf_le_left).op (transitionSection L x y W hx hy)
    rw [localGenerator_coordinate, localGenerator_coordinate, transitionSection_restrict]
    exact sub_eq_iff_eq_add.mpr
      (transitionSection_comp L x y z (W ⊓ frameOpen L z)
        (inf_le_left.trans hx) (inf_le_left.trans hy) inf_le_right).symm

#print axioms localGenerator_overlap
#print axioms localGenerator_coordinate
#print axioms localGenerator
#print axioms transitionSection_comp
#print axioms transitionSection_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
