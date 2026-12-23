module

public import HodgeLean.Foundations.Motives.CorrespondenceProductDegrees
public import HodgeLean.Foundations.Motives.CorrespondenceProductTrace
public import HodgeLean.Foundations.Motives.CorrespondenceIntegration

@[expose] public section

/-! # Projection cup tests for integration
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Multiplying a projection cup on the left combines the first-factor classes. -/
theorem projectionCup_first_mul (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (i u v j m k : ℕ) (hj : u + v = j) (hm : i + u = m) (h : i + j = k)
    (a : HQ X i) (b : HQ X u) (c : HQ Y v) :
    (cupProductOf (gagam_product X Y)).cup h
      (homPullback (X := X) (Y := gagam_product X Y)
        (CartesianMonoidalCategory.fst X Y) i a)
      ((cupProductOf (gagam_product X Y)).cup hj
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) u b)
        (homPullback (X := Y) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.snd X Y) v c)) =
    (cupProductOf (gagam_product X Y)).cup (by omega)
      (homPullback (X := X) (Y := gagam_product X Y)
        (CartesianMonoidalCategory.fst X Y) m
        ((cupProductOf X).cup hm a b))
      (homPullback (X := Y) (Y := gagam_product X Y)
        (CartesianMonoidalCategory.snd X Y) v c) := by
  rw [spec_homPullback_cup (X := X) (Y := gagam_product X Y)
    (CartesianMonoidalCategory.fst X Y) hm a b]
  exact ((cupProductOf (gagam_product X Y)).assoc hm hj (by omega) h _ _ _).symm

end HodgeLean.Foundations.Motives
