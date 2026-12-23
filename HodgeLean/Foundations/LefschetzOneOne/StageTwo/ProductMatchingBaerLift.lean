module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrameSections
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameRestrictionComposition
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticCocycleProduct
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticMatchingGauge

/-! Actual Baer generators on the product matching cover. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.ProductBaer
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable (c d : Cocycle X)

/-- The actual Baer generator in a pair of canonical matching frames on their common open.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
def chartLift (i : (c.product d).I) :
    (analyticBaerSequence (Matching.line c) (Matching.line d)).X₂.obj.obj (Opposite.op ((c.product d).opens i)) :=
  BaerFrames.lift (L := Matching.line c) (M := Matching.line d) _
    (restrictFrame (L := Matching.line c) (homOfLE inf_le_left) (Matching.frame c i.1))
    (restrictFrame (L := Matching.line d) (homOfLE inf_le_right) (Matching.frame d i.2))

/-- The product-chart Baer generator has the literal integer-generator image.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
theorem chartLift_projection (i : (c.product d).I) :
    (analyticBaerSequence (Matching.line c) (Matching.line d)).g.hom.app (Opposite.op ((c.product d).opens i)) (chartLift c d i) =
      UnitExtension.generator ((c.product d).opens i) :=
  BaerFrames.lift_projection _ _ _

/-- Restricting a product-chart generator retains the two canonical restricted frames.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem chartLift_restrict (i : (c.product d).I) (V : Open X)
    (h : V ≤ (c.product d).opens i) :
    (analyticBaerSequence (Matching.line c) (Matching.line d)).X₂.obj.map (homOfLE h).op
      (chartLift c d i) =
      BaerFrames.lift V
        (restrictFrame (L := Matching.line c) (homOfLE (h.trans inf_le_left))
          (Matching.frame c i.1))
        (restrictFrame (L := Matching.line d) (homOfLE (h.trans inf_le_right))
          (Matching.frame d i.2)) := by
  dsimp only [chartLift]
  rw [BaerFrames.lift_restrict]
  have hc := restrictFrame_trans (L := Matching.line c) (U := c.opens i.1)
    (V := (c.product d).opens i) (W := V) (Matching.frame c i.1) inf_le_left h
  have hd := restrictFrame_trans (L := Matching.line d) (U := d.opens i.2)
    (V := (c.product d).opens i) (W := V) (Matching.frame d i.2) inf_le_right h
  exact congrArg₂ (BaerFrames.lift (L := Matching.line c) (M := Matching.line d) V) hc hd

/-- Product-chart generator differences are exactly the product cocycle's additive unit sections.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem chartLift_sub (i j : (c.product d).I) (W : Open X)
    (hi : W ≤ (c.product d).opens i) (hj : W ≤ (c.product d).opens j) :
    (analyticBaerSequence (Matching.line c) (Matching.line d)).X₂.obj.map (homOfLE hi).op
        (chartLift c d i) -
      (analyticBaerSequence (Matching.line c) (Matching.line d)).X₂.obj.map (homOfLE hj).op
        (chartLift c d j) =
      (analyticBaerSequence (Matching.line c) (Matching.line d)).f.hom.app (Opposite.op W)
        (Matching.cocycleSection (c.product d) i j W hi hj) := by
  rw [chartLift_restrict, chartLift_restrict, BaerFrames.lift_sub]
  apply congrArg ((analyticBaerSequence (Matching.line c) (Matching.line d)).f.hom.app
    (Opposite.op W))
  dsimp only [openFrameChangeSection, Matching.cocycleSection]
  rw [Matching.frame_transitionUnit, Matching.frame_transitionUnit]
  rfl

#print axioms chartLift_sub
#print axioms chartLift_projection
#print axioms chartLift_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.ProductBaer
