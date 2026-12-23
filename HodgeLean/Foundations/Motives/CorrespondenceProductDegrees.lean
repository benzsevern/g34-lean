module

public import HodgeLean.Foundations.Motives.CorrespondenceProductCohomology
public import HodgeLean.RealDefs.TopDegreeRank

@[expose] public section

/-! # Degree bounds for product tests
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- A top-degree projection cup vanishes unless both factor degrees are top degrees. -/
theorem projectionCup_top_eq_zero_of_degree_ne (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (h : p + q = 2 * (nX + nY))
    (hp : p ≠ 2 * nX) (a : HQ X p) (b : HQ Y q) :
    (cupProductOf (gagam_product X Y)).cup h
      (homPullback (X := X) (Y := gagam_product X Y)
        (CartesianMonoidalCategory.fst X Y) p a)
      (homPullback (X := Y) (Y := gagam_product X Y)
        (CartesianMonoidalCategory.snd X Y) q b) = 0 := by
  by_cases hpx : 2 * nX < p
  · letI : SmoothOfRelativeDimension nX X.hom := by
      rw [← hX]
      infer_instance
    letI : Subsingleton (HQ X p) := j5d_subsingleton_HQ_of_lt X nX hpx
    rw [Subsingleton.elim a 0, map_zero, map_zero, LinearMap.zero_apply]
  · have hqy : 2 * nY < q := by omega
    letI : SmoothOfRelativeDimension nY Y.hom := by
      rw [← hY]
      infer_instance
    letI : Subsingleton (HQ Y q) := j5d_subsingleton_HQ_of_lt Y nY hqy
    rw [Subsingleton.elim b 0, map_zero, map_zero]

end HodgeLean.Foundations.Motives
