module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionIntegration
public import HodgeLean.Foundations.Motives.CorrespondenceProductDegrees

@[expose] public section

/-! # Factor degrees in projection integration
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Projection integration kills external products whose first factor is outside top degree. -/
theorem integration_snd_projectionCup_eq_zero (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q u v : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p = q + nX) (huv : u + v = 2 * p)
    (hu : u ≠ 2 * nX) (a : HQ X u) (b : HQ Y v) :
    gysin (X := gagam_product X Y) (Y := Y)
      (CartesianMonoidalCategory.snd X Y) (nX + nY) nY p q hq (by omega)
      ((cupProductOf (gagam_product X Y)).cup huv
        (homPullback (X := X) (Y := gagam_product X Y) (CartesianMonoidalCategory.fst X Y) u a)
        (homPullback (X := Y) (Y := gagam_product X Y) (CartesianMonoidalCategory.snd X Y) v b)) = 0 := by
  symm
  apply integration_eq_of_pairing _ (nX + nY) nY p q hY hq (by omega)
  intro c
  unfold pairing
  rw [map_zero, LinearMap.zero_apply, map_zero]
  rw [(cupProductOf (gagam_product X Y)).assoc huv
    (show v + 2 * (nY - q) = v + 2 * (nY - q) from rfl) (by omega) (by omega)]
  rw [← spec_homPullback_cup (X := Y) (Y := gagam_product X Y)
    (CartesianMonoidalCategory.snd X Y) rfl b c]
  rw [projectionCup_top_eq_zero_of_degree_ne X Y nX nY u
    (v + 2 * (nY - q)) hX hY (by omega) hu, map_zero]

end HodgeLean.Foundations.Motives
