module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveProductTrace
public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceDegreeOtherCup

@[expose] public section

/-! # Actual projective product trace on other first-factor degrees
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original transported product trace vanishes on every ordered cup
outside the top first-factor degree.
Source: Hatcher, Algebraic Topology, §§3.2 and 3.3. -/
theorem projectiveProductTrace_projection_cup_other_degree (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX q i j : ℕ) (h : i + j = 2 * (nX + q)) (hi : i ≠ 2 * nX)
    (a : HQ X i) (b : HQ Y j) :
    projectiveProductTrace X Y nX q
      ((cupProductOf (gagam_product X Y)).cup h
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) i a)
        (homPullback (X := Y) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.snd X Y) j b)) = 0 := by
  unfold projectiveProductTrace
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [productSingularComparison_projection_cup,
    singularProductTraceDegree_projection_cup_other_degree _ _ _ _ _ _ _ _ i j h hi]
  exact map_zero _

end HodgeLean.Foundations.Motives
