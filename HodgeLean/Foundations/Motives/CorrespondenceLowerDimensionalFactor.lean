module

public import HodgeLean.Foundations.Motives.CorrespondenceDimensionCycleVanishing
public import HodgeLean.Foundations.Motives.CorrespondenceConstantProper

@[expose] public section

/-! # Prime trace transport through a smaller smooth projective variety
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A cycle above the intermediate dimension pushes to zero. -/
theorem cycle_push_through_lower_dimension_eq_zero
    {X Z Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (t : X ⟶ Z) (s : Z ⟶ Y) [QuasiCompact t.left] [QuasiCompact s.left]
    (k : ℕ) (hk : TopologicalSpace.dim Z.left < k)
    (c : AlgebraicCycle X.left ℚ) (hc : c ∈ a2_dimCycles X.left ℚ k) :
    a1p_pushforward (t ≫ s).left c = 0 := by
  have ht := a2_pushforward_mem_dimCycles t ℚ k c hc
  have hz := dimensionCycle_eq_zero_above_dimension Z _ k rfl hk _ ht
  change a1p_pushforward (t.left ≫ s.left) c = 0
  rw [a1p_pushforward_comp, hz, a1x_pushforward_zero]

/-- A test above the intermediate top degree pulls back to zero. -/
theorem homPullback_through_lower_dimension_eq_zero
    {X Z Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (t : X ⟶ Z) (s : Z ⟶ Y)
    (k : ℕ) (hk : 2 * TopologicalSpace.dim Z.left < k) (b : HQ Y k) :
    homPullback (t ≫ s) k b = 0 := by
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.left) Z.hom := inferInstance
  letI : Subsingleton (HQ Z k) := j5d_subsingleton_HQ_of_lt Z _ hk
  rw [spec_homPullback_comp, LinearMap.comp_apply,
    Subsingleton.elim (homPullback s k b) 0, map_zero]

/-- The actual prime trace identity holds through any smaller smooth projective factor. -/
theorem prime_pushforward_trace_through_lower_dimension
    {X Z Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (t : X ⟶ Z) (s : Z ⟶ Y) [QuasiCompact t.left] [QuasiCompact s.left]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hp : p ≤ nX) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (hsmall : TopologicalSpace.dim Z.left < nX - p)
    (z : X.left) (hz : Order.coheight z = p) (b : HQ Y (2 * (nY - q))) :
    pairing Y nY q (nY - q) (by omega)
        (ccm3_cycleClass Y q (a1p_pushforward (t ≫ s).left
          (by classical exact Function.locallyFinsuppWithin.single z (1 : ℚ)))) b =
      pairing X nX p (nY - q) (by omega)
        (cycleComponentSheafClass X z hz) (homPullback (t ≫ s) (2 * (nY - q)) b) := by
  classical
  have hc := codimCycles_le_dimensionCycles X nX p hX hp
    (a3m_single_mem_codimCycles X.left p z hz)
  have hzero : ccm3_cycleClass Y q 0 = 0 := (cycleClassAddHom Y q).map_zero
  rw [cycle_push_through_lower_dimension_eq_zero t s (nX - p) hsmall _ hc, hzero,
    homPullback_through_lower_dimension_eq_zero t s (2 * (nY - q)) (by omega)]
  simp only [pairing, map_zero, LinearMap.zero_apply]

end HodgeLean.Foundations.Motives
