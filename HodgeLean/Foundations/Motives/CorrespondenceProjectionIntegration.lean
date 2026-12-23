module

public import HodgeLean.Foundations.Motives.CorrespondenceProductTrace
public import HodgeLean.Foundations.Motives.CorrespondenceIntegrationProjection

@[expose] public section

/-! # Integration of external products with a top first factor
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Integration of a top class pulled from the first factor is its trace times the unit. -/
theorem integration_snd_top_first (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (a : HQ X (2 * nX)) :
    gysin (X := gagam_product X Y) (Y := Y)
      (CartesianMonoidalCategory.snd X Y) (nX + nY) nY nX 0 (by omega) (by omega)
      (homPullback (X := X) (Y := gagam_product X Y) (CartesianMonoidalCategory.fst X Y) (2 * nX) a) =
      trace X nX a • cupUnit Y := by
  symm
  apply integration_eq_of_pairing _ (nX + nY) nY nX 0 hY (by omega) (by omega)
  intro b
  simp only [Nat.sub_zero, Nat.mul_zero] at b ⊢
  unfold pairing
  rw [map_smul, LinearMap.smul_apply, map_smul]
  have hu : (cupProductOf Y).cup (show 0 + 2 * nY = 2 * nY by omega)
      (cupUnit Y) b = b := (cupProductOf Y).one_cup b
  calc
    _ = trace X nX a • trace Y nY b :=
      congrArg (fun z => trace X nX a • trace Y nY z) hu
    _ = _ := (trace_projectionCup_top X Y nX nY hX hY a b).symm

end HodgeLean.Foundations.Motives
