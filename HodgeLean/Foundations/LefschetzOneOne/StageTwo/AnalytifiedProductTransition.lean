module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedCocycle
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticCocycleProduct
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.CocycleProduct

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluation multiplies the actual product transition units on the intersection cover.
Source: Serre, GAGA, §2; Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem analytifiedProductTransition (c d : Curves.Picard.LineBundles.Cocycle X.left)
    (i j : c.I × d.I) (V : Open X)
    (hi : V ≤ ((analytifiedCocycle X c).product (analytifiedCocycle X d)).opens i)
    (hj : V ≤ ((analytifiedCocycle X c).product (analytifiedCocycle X d)).opens j) :
    (analytifiedCocycle X (c.product d)).value i j V hi hj =
      ((analytifiedCocycle X c).product (analytifiedCocycle X d)).value i j V hi hj := by
  let U := (c.opens i.1 ⊓ d.opens i.2) ⊓ (c.opens j.1 ⊓ d.opens j.2)
  have hV : V ≤ (TopologicalSpace.Opens.map (analyticToZariski X)).obj U := le_inf hi hj
  have hc := analytifiedTransition_of_source X c i.1 j.1 U
    (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) V hV
  have hd := analytifiedTransition_of_source X d i.2 j.2 U
    (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) V hV
  have hp := analytifiedTransition_of_source X (c.product d) i j U
    inf_le_left inf_le_right V hV
  change analytifiedTransition X (c.product d) i j V hi hj =
    analytifiedTransition X c i.1 j.1 V (hi.trans inf_le_left) (hj.trans inf_le_left) *
      analytifiedTransition X d i.2 j.2 V (hi.trans inf_le_right) (hj.trans inf_le_right)
  rw [hp, hc, hd]
  exact (analytifyUnitHom X U V hV).map_mul _ _

#print axioms analytifiedProductTransition
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
