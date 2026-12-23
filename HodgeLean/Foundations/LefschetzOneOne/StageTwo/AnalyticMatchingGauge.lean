module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticMatchingTransitions
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFramePresheaf

@[expose] public section

/-! # Comparing the chosen analytic atlas to the matching-coordinate frames -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.Matching
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The actual unit changing a chosen line frame into a matching-coordinate frame. -/
def gaugeUnit (c : Cocycle X) (x : ComplexPoint X) (i : c.I)
    (W : Open X) (hx : W ≤ frameOpen (line c) x) (hi : W ≤ c.opens i) :
    (Section X W)ˣ :=
  transitionUnit (restrictFrame (L := line c) (homOfLE hx) (chosenFrame (line c) x))
    (restrictFrame (L := line c) (homOfLE hi) (frame c i)) W le_rfl

/-- Matching-frame gauge units commute with actual sheaf restriction. -/
theorem gaugeUnit_restrict (c : Cocycle X) (x : ComplexPoint X) (i : c.I)
    {V W : Open X} (hx : W ≤ frameOpen (line c) x) (hi : W ≤ c.opens i) (k : V ≤ W) :
    Units.map ((analyticRing X).obj.map (homOfLE k).op).hom (gaugeUnit c x i W hx hi) =
      gaugeUnit c x i V (k.trans hx) (k.trans hi) := by
  apply Units.ext
  exact transitionCoefficient_restrict
    (restrictFrame (L := line c) (homOfLE hx) (chosenFrame (line c) x))
    (restrictFrame (L := line c) (homOfLE hi) (frame c i)) le_rfl k

/-- Changing the matching chart composes its original cocycle with the gauge unit. -/
theorem gaugeUnit_comp_right (c : Cocycle X) (x : ComplexPoint X) (i j : c.I)
    (W : Open X) (hx : W ≤ frameOpen (line c) x) (hi : W ≤ c.opens i) (hj : W ≤ c.opens j) :
    gaugeUnit c x i W hx hi * c.value i j W hi hj = gaugeUnit c x j W hx hj := by
  rw [← frame_transitionUnit]
  exact transitionUnit_comp _ _ _ W le_rfl

/-- Changing the chosen atlas frame composes its actual atlas transition with the gauge unit. -/
theorem gaugeUnit_comp_left (c : Cocycle X) (x y : ComplexPoint X) (i : c.I)
    (W : Open X) (hx : W ≤ frameOpen (line c) x) (hy : W ≤ frameOpen (line c) y)
    (hi : W ≤ c.opens i) :
    atlasTransition (line c) x y W hx hy * gaugeUnit c y i W hy hi =
      gaugeUnit c x i W hx hi :=
  transitionUnit_comp _ _ _ W le_rfl

/-- Matching-frame gauge coordinates in the fixed additive unit sheaf. -/
def gaugeSection (c : Cocycle X) (x : ComplexPoint X) (i : c.I)
    (W : Open X) (hx : W ≤ frameOpen (line c) x) (hi : W ≤ c.opens i) :
    (kernelSheaf X).obj.obj (Opposite.op W) :=
  @Additive.ofMul ((Section X W)ˣ) (gaugeUnit c x i W hx hi)

/-- Additive matching-frame gauge sections commute with restriction. -/
theorem gaugeSection_restrict (c : Cocycle X) (x : ComplexPoint X) (i : c.I)
    {V W : Open X} (hx : W ≤ frameOpen (line c) x) (hi : W ≤ c.opens i) (k : V ≤ W) :
    (kernelSheaf X).obj.map (homOfLE k).op (gaugeSection c x i W hx hi) =
      gaugeSection c x i V (k.trans hx) (k.trans hi) := by
  exact congrArg Additive.ofMul (gaugeUnit_restrict c x i hx hi k)

/-- A supplied cocycle unit as a section of the fixed additive kernel sheaf. -/
def cocycleSection (c : Cocycle X) (i j : c.I)
    (W : Open X) (hi : W ≤ c.opens i) (hj : W ≤ c.opens j) :
    (kernelSheaf X).obj.obj (Opposite.op W) :=
  @Additive.ofMul ((Section X W)ˣ) (c.value i j W hi hj)

/-- The additive matching-chart gauge identity retains the supplied cocycle unit. -/
theorem gaugeSection_comp_right (c : Cocycle X) (x : ComplexPoint X) (i j : c.I)
    (W : Open X) (hx : W ≤ frameOpen (line c) x) (hi : W ≤ c.opens i) (hj : W ≤ c.opens j) :
    gaugeSection c x i W hx hi + cocycleSection c i j W hi hj =
      gaugeSection c x j W hx hj := by
  exact congrArg Additive.ofMul (gaugeUnit_comp_right c x i j W hx hi hj)

/-- The additive chosen-atlas gauge identity retains the actual line transition. -/
theorem gaugeSection_comp_left (c : Cocycle X) (x y : ComplexPoint X) (i : c.I)
    (W : Open X) (hx : W ≤ frameOpen (line c) x) (hy : W ≤ frameOpen (line c) y)
    (hi : W ≤ c.opens i) :
    transitionSection (line c) x y W hx hy + gaugeSection c y i W hy hi =
      gaugeSection c x i W hx hi := by
  exact congrArg Additive.ofMul (gaugeUnit_comp_left c x y i W hx hy hi)

#print axioms gaugeUnit_restrict
#print axioms gaugeUnit_comp_right
#print axioms gaugeUnit_comp_left
#print axioms gaugeSection_restrict
#print axioms gaugeSection_comp_right
#print axioms gaugeSection_comp_left
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.Matching
