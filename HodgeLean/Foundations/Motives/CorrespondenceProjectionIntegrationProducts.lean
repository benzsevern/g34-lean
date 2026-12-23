module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionIntegrationDegrees

@[expose] public section

/-! # External products under projection integration
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Integrating an external product with top first factor multiplies the second by its trace. -/
theorem integration_snd_projectionCup_top (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hq : q ≤ nY)
    (a : HQ X (2 * nX)) (b : HQ Y (2 * q)) :
    gysin (X := gagam_product X Y) (Y := Y)
      (CartesianMonoidalCategory.snd X Y) (nX + nY) nY (nX + q) q hq (by omega)
      ((cupProductOf (gagam_product X Y)).cup (by omega)
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) (2 * nX) a)
        (homPullback (X := Y) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.snd X Y) (2 * q) b)) = trace X nX a • b := by
  symm
  apply integration_eq_of_pairing _ (nX + nY) nY (nX + q) q hY hq (by omega)
  intro c
  unfold pairing
  rw [map_smul, LinearMap.smul_apply, map_smul]
  rw [(cupProductOf (gagam_product X Y)).assoc
    (show 2 * nX + 2 * q = 2 * (nX + q) by omega)
    (show 2 * q + 2 * (nY - q) = 2 * nY by omega) (by omega) (by omega)]
  rw [← spec_homPullback_cup (X := Y) (Y := gagam_product X Y)
    (CartesianMonoidalCategory.snd X Y) (show 2 * q + 2 * (nY - q) = 2 * nY by omega) b c]
  exact (trace_projectionCup_top X Y nX nY hX hY a
    ((cupProductOf Y).cup (by omega) b c)).symm

end HodgeLean.Foundations.Motives
