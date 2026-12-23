module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveProductTraceCup
public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveProductTraceOtherCup
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionIntegrationProducts
public import HodgeLean.Foundations.Motives.CorrespondenceActionLinear

@[expose] public section

/-! # Original singular product trace equals retained projection integration
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual transported singular product trace is the original adjoint
projection integration on every cohomology class.
Source: Hatcher, Algebraic Topology, §§3.2 and 3.3; Fulton, Intersection Theory, §19.1. -/
theorem projectiveProductTrace_eq_projection_integration (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hq : q ≤ nY)
    (c : HQ (gagam_product X Y) (2 * (nX + q))) :
    projectiveProductTrace X Y nX q c =
      gysin (X := gagam_product X Y) (Y := Y)
        (CartesianMonoidalCategory.snd X Y) (nX + nY) nY (nX + q) q hq (by omega) c := by
  let L := integrationLinear (X := gagam_product X Y) (Y := Y)
    (CartesianMonoidalCategory.snd X Y) (nX + nY) nY (nX + q) q hY hq (by omega)
  have hL (u : HQ (gagam_product X Y) (2 * (nX + q))) : L u =
      gysin (X := gagam_product X Y) (Y := Y)
        (CartesianMonoidalCategory.snd X Y) (nX + nY) nY (nX + q) q hq (by omega) u := rfl
  change projectiveProductTrace X Y nX q c = L c
  apply productCohomology_induction X Y (2 * (nX + q))
    (fun c => projectiveProductTrace X Y nX q c = L c)
  · rw [map_zero, map_zero]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro i j h a b
    rw [hL]
    by_cases hi : i = 2 * nX
    · subst i
      have hj : j = 2 * q := by omega
      subst j
      rw [projectiveProductTrace_projection_cup,
        integration_snd_projectionCup_top X Y nX nY q hX hY hq]
    · rw [projectiveProductTrace_projection_cup_other_degree X Y nX q i j h hi,
        integration_snd_projectionCup_eq_zero X Y nX nY (nX + q) q i j hX hY hq
          (by omega) h hi]

end HodgeLean.Foundations.Motives
