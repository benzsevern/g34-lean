module

public import HodgeLean.Foundations.Motives.CorrespondenceRealizationLinear
public import HodgeLean.Foundations.Motives.CorrespondencePerfectPairingProof
public import HodgeLean.Foundations.Motives.CorrespondencePushGrading
public import HodgeLean.Adapters.AbelianHomPullback

@[expose] public section

/-! # Proper realization for maps factoring through the complex point
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A positive-dimensional cycle has zero pushforward to the complex point. -/
theorem cycle_push_to_point_eq_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (t : X ⟶ ccm16_point) [QuasiCompact t.left]
    (k : ℕ) (hk : 0 < k) (c : AlgebraicCycle X.left ℚ)
    (hc : c ∈ a2_dimCycles X.left ℚ k) : a1p_pushforward t.left c = 0 := by
  have ht := a2_pushforward_mem_dimCycles t ℚ k c hc
  haveI : Subsingleton ccm16_point.left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  ext y
  by_contra hn
  have he := ht y hn
  have hy : Order.height y = 0 :=
    Order.height_eq_zero.mpr (fun z _ => le_of_eq (Subsingleton.elim _ _))
  rw [hy] at he
  have : k = 0 := by exact_mod_cast he.symm
  omega

/-- Positive-degree cohomology pulls back to zero through the complex point. -/
theorem homPullback_through_point_eq_zero {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (t : X ⟶ ccm16_point) (s : ccm16_point ⟶ Y)
    (k : ℕ) (hk : 0 < k) (b : HQ Y k) : homPullback (t ≫ s) k b = 0 := by
  letI : SmoothOfRelativeDimension 0 ccm16_point.hom := by
    change SmoothOfRelativeDimension 0 (𝟙 (Spec ↧ℂ))
    infer_instance
  letI : Subsingleton (HQ ccm16_point k) :=
    j5d_subsingleton_HQ_of_lt ccm16_point 0 (by omega)
  rw [spec_homPullback_comp, LinearMap.comp_apply,
    Subsingleton.elim (homPullback s k b) 0, map_zero]

/-- In degrees below the source top degree, a map through the complex point
has zero adjoint Gysin image. -/
theorem gysin_through_point_eq_zero {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (t : X ⟶ ccm16_point) (s : ccm16_point ⟶ Y)
    (nX nY p q : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hp : p < nX) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (a : HQ X (2 * p)) : gysin (t ≫ s) nX nY p q hq hd a = 0 := by
  let l : HQ Y (2 * (nY - q)) →ₗ[ℚ] ℚ :=
    (trace X nX).comp (((cupProductOf X).cup (by omega) a).comp
      (homPullback (t ≫ s) (2 * (nY - q))))
  have hz : ∀ b : HQ Y (2 * (nY - q)),
      pairing Y nY q (nY - q) (by omega) 0 b = l b := by
    intro b
    change _ = trace X nX ((cupProductOf X).cup _ a
      (homPullback (t ≫ s) (2 * (nY - q)) b))
    rw [homPullback_through_point_eq_zero t s (2 * (nY - q)) (by omega), map_zero, map_zero]
    simp only [pairing, map_zero, LinearMap.zero_apply]
  have hg : ∀ b : HQ Y (2 * (nY - q)),
      pairing Y nY q (nY - q) (by omega)
        (gysin (t ≫ s) nX nY p q hq hd a) b = l b :=
    Classical.epsilon_spec (show ∃ z : HQ Y (2 * q),
      ∀ b : HQ Y (2 * (nY - q)),
        pairing Y nY q (nY - q) (by omega) z b = l b from ⟨0, hz⟩)
  exact (perfect_pairing_projective Y nY q (nY - q) hY (by omega) l).unique hg hz

/-- Proper realization agrees with Gysin for a map through the complex point
below the source top degree. Both images vanish in this range. -/
theorem proper_realize_through_point {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (t : X ⟶ ccm16_point) (s : ccm16_point ⟶ Y)
    [QuasiCompact t.left] [QuasiCompact s.left] [IsProper (t ≫ s).left]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY)
    (hp : p < nX) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (a : a3i_ChowTotal X.left) (ha : a ∈ chowPiece X.left (p : ℤ)) :
    realize Y q (push X Y (t ≫ s) a) =
      gysin (t ≫ s) nX nY p q hq hd (realize X p a) := by
  classical
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  rw [push_cycleQuotient]
  change realize Y q (cycleQuotient Y.left (a1p_pushforward (t.left ≫ s.left) c)) = _
  rw [a1p_pushforward_comp,
    cycle_push_to_point_eq_zero X t (nX - p) (by omega) c
      (codimCycles_le_dimensionCycles X nX p hX (by omega) hc),
    a1x_pushforward_zero, map_zero, realize_zero,
    gysin_through_point_eq_zero t s nX nY p q hY hp hq hd]

end HodgeLean.Foundations.Motives
