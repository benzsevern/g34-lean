module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveProductTrace
public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceDegreeCup

@[expose] public section

/-! # Actual projective product trace on top first-factor cups
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual transported product trace retains the original top trace
coefficient on every ordered cup with top first factor.
Source: Hatcher, Algebraic Topology, §§3.2 and 3.3. -/
theorem projectiveProductTrace_projection_cup (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX q : ℕ) (a : HQ X (2 * nX)) (b : HQ Y (2 * q)) :
    projectiveProductTrace X Y nX q
      ((cupProductOf (gagam_product X Y)).cup (by omega)
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) (2 * nX) a)
        (homPullback (X := Y) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.snd X Y) (2 * q) b)) = trace X nX a • b := by
  unfold projectiveProductTrace
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [productSingularComparison_projection_cup, singularProductTraceDegree_projection_cup]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, map_smul]

end HodgeLean.Foundations.Motives
