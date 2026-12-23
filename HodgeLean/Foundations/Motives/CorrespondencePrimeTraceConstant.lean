module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantProper

@[expose] public section

/-! # Prime trace transport through the complex point
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Prime trace adjunction for a map through the complex point below top
source codimension, retaining the actual cycle pushforward.
Source: Fulton, Intersection Theory, second edition, §§1.4, 19.1. -/
theorem prime_pushforward_trace_through_point {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (t : X ⟶ ccm16_point) (s : ccm16_point ⟶ Y)
    [QuasiCompact t.left] [QuasiCompact s.left]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hp : p < nX) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (z : X.left) (hz : Order.coheight z = p)
    (b : HQ Y (2 * (nY - q))) :
    pairing Y nY q (nY - q) (by omega)
        (ccm3_cycleClass Y q (a1p_pushforward (t ≫ s).left
          (by classical exact Function.locallyFinsuppWithin.single z (1 : ℚ)))) b =
      pairing X nX p (nY - q) (by omega)
        (cycleComponentSheafClass X z hz) (homPullback (t ≫ s) (2 * (nY - q)) b) := by
  classical
  have hc := codimCycles_le_dimensionCycles X nX p hX (by omega)
    (a3m_single_mem_codimCycles X.left p z hz)
  change pairing Y nY q (nY - q) _
    (ccm3_cycleClass Y q (a1p_pushforward (t.left ≫ s.left)
      (Function.locallyFinsuppWithin.single z (1 : ℚ)))) b = _
  have hzero : ccm3_cycleClass Y q 0 = 0 := (cycleClassAddHom Y q).map_zero
  rw [a1p_pushforward_comp,
    cycle_push_to_point_eq_zero X t (nX - p) (by omega) _ hc,
    a1x_pushforward_zero, hzero,
    homPullback_through_point_eq_zero t s (2 * (nY - q)) (by omega)]
  simp only [pairing, map_zero, LinearMap.zero_apply]

#print axioms prime_pushforward_trace_through_point
end HodgeLean.Foundations.Motives
