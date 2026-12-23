module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticMatchingSheaf
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.TransitionRestriction

@[expose] public section

/-! # Transition units of the actual analytic matching frames -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.Matching
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- A chart generator has the supplied unit as its coordinate in any second chart. -/
theorem coordinate_chartGenerator (c : Cocycle X) (i j : c.I)
    (W : Open X) (hi : W ≤ c.opens i) (hj : W ≤ c.opens j) :
    coordinate j hj (chartSection i hi (1 : Section X W)) =
      (c.value i j W hi hj : Section X W) := by
  dsimp only [coordinate, chartSection]
  rw [map_mul, map_one, map_one, mul_one]
  exact congrArg Units.val (c.restrict i j (W ⊓ c.opens j) W hi hj
    (inf_le_left.trans hi) inf_le_right (le_inf le_rfl hj))

/-- The actual sheaf-module frame changes recover the supplied holomorphic transition coefficients. -/
theorem frame_transitionCoefficient (c : Cocycle X) (i j : c.I)
    (W : Open X) (hi : W ≤ c.opens i) (hj : W ≤ c.opens j) :
    transitionCoefficient (L := line c)
      (restrictFrame (L := line c) (homOfLE hi) (frame c i))
      (restrictFrame (L := line c) (homOfLE hj) (frame c j)) W le_rfl =
        (c.value i j W hi hj : Section X W) := by
  change coordinate j hj (chartSection i hi (1 : Section X W)) = _
  exact coordinate_chartGenerator c i j W hi hj

/-- The actual invertible frame-change section is the original cocycle unit. -/
theorem frame_transitionUnit (c : Cocycle X) (i j : c.I)
    (W : Open X) (hi : W ≤ c.opens i) (hj : W ≤ c.opens j) :
    transitionUnit (L := line c)
      (restrictFrame (L := line c) (homOfLE hi) (frame c i))
      (restrictFrame (L := line c) (homOfLE hj) (frame c j)) W le_rfl = c.value i j W hi hj := by
  apply Units.ext
  exact frame_transitionCoefficient c i j W hi hj

#print axioms coordinate_chartGenerator
#print axioms frame_transitionCoefficient
#print axioms frame_transitionUnit
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.Matching
