module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticMatchingGauge
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameExtension

/-! Actual sheaf extensions with generators on an arbitrary analytic cocycle cover. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- An actual unit-sheaf extension with generator sections on the supplied cocycle cover.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
structure CocycleExtension (c : Cocycle X) where
  middle : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))
  inclusion : kernelSheaf X ⟶ middle
  projection : middle ⟶ UnitExtension.integers X
  zero : inclusion ≫ projection = 0
  exact : (ShortComplex.mk inclusion projection zero).ShortExact
  lift : ∀ i : c.I, middle.obj.obj (Opposite.op (c.opens i))
  lift_projection : ∀ i, projection.hom.app (Opposite.op (c.opens i)) (lift i) =
    UnitExtension.generator (c.opens i)
  overlap : ∀ (i j : c.I) (W : Open X) (hi : W ≤ c.opens i) (hj : W ≤ c.opens j),
    middle.obj.map (homOfLE hi).op (lift i) -
      middle.obj.map (homOfLE hj).op (lift j) =
        inclusion.hom.app (Opposite.op W) (Matching.cocycleSection c i j W hi hj)

/-- The supplied cocycle governs affine kernel-coordinate changes of the actual local lifts.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem CocycleExtension.lift_change {c : Cocycle X} (F : CocycleExtension c)
    (i j : c.I) (W : Open X) (hi : W ≤ c.opens i) (hj : W ≤ c.opens j)
    (a : (kernelSheaf X).obj.obj (Opposite.op W)) :
    F.inclusion.hom.app (Opposite.op W) a + F.middle.obj.map (homOfLE hi).op (F.lift i) =
      F.inclusion.hom.app (Opposite.op W) (a + Matching.cocycleSection c i j W hi hj) +
        F.middle.obj.map (homOfLE hj).op (F.lift j) := by
  rw [map_add, ← F.overlap i j W hi hj]
  abel

#print axioms CocycleExtension.lift_change
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
