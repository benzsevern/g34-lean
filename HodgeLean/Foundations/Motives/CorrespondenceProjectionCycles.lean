module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionDivisors
public import HodgeLean.Foundations.Motives.CorrespondencePrincipalCycles

@[expose] public section

/-! # Literal inverse images of principal divisors under projection
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Curves
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Projection pulls a principal divisor back to the divisor of the pulled rational function,
with the literal rational cycle coefficients and a possibly singular integral base.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem projection_principalDivisor_pullback
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [LocallyOfFiniteType Y.hom] [IsProjective Y.hom]
    (φ : Y.left.functionField) :
    ccm3_flatPullback (a2g_fst Y X)
        ((principalDivisor Y.left φ : AlgebraicCycle Y.left ℤ).mapRange
          (Int.cast : ℤ → ℚ) Int.cast_zero) =
      (principalDivisor (gagam_product Y X).left
        (a2r_ffHom (a2g_fst Y X)
          (genericPoint_map_of_surjective (a2g_fst Y X) a2g_fst_surjective) φ) :
          AlgebraicCycle (gagam_product Y X).left ℤ).mapRange
            (Int.cast : ℤ → ℚ) Int.cast_zero := by
  classical
  let P := gagam_product Y X
  let F : P ⟶ Y := CartesianMonoidalCategory.fst Y X
  letI : IsIntegral P.left := inferInstanceAs (IsIntegral (gagam_product Y X).left)
  letI : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  letI : IsNoetherian Y.left := ⟨⟩
  letI : CompactSpace P.left := QuasiCompact.compactSpace_of_compactSpace P.hom
  letI : IsNoetherian P.left := ⟨⟩
  letI : Flat F.left := by
    change Flat (Limits.pullback.fst Y.hom X.hom)
    infer_instance
  letI (w : Y.left) : IsIntegral (ccm3_inverseIdeal F.left w).subscheme := by
    change IsIntegral (ccm3_inverseIdeal (a2g_fst Y X) w).subscheme
    infer_instance
  let ψ : P.left.functionField := a2r_ffHom F.left
    (genericPoint_map_of_surjective F.left a2g_fst_surjective) φ
  change ccm3_flatPullback F.left
      ((principalDivisor Y.left φ : AlgebraicCycle Y.left ℤ).mapRange
        (Int.cast : ℤ → ℚ) Int.cast_zero) =
    (principalDivisor P.left ψ : AlgebraicCycle P.left ℤ).mapRange
      (Int.cast : ℤ → ℚ) Int.cast_zero
  have hprime (w : Y.left) : ccm3_flatPullbackPrime F.left w (a2g_genPt F.left w) = 1 := by
    change a2g_fundCycle (ccm3_inverseIdeal F.left w).subschemeι (a2g_genPt F.left w) = 1
    rw [a2g_fundCycle_of_isIntegral]
    simp only [a2g_genPt, Function.locallyFinsuppWithin.single_apply, ↓reduceIte]
  ext x
  rw [a3i_flatPullback_apply F]
  simp only [Function.locallyFinsuppWithin.mapRange_apply, a2r_principalDivisor_apply]
  by_cases hx : Order.coheight x = 1
  · by_cases hy : Order.coheight (F.left x) = 1
    · have hg := generic_inverse_eq_of_coheight F x 1 hy hx.le
      have hp := hprime (F.left x)
      rw [hg] at hp
      have hc := projection_principalDivisor_coeff X Y (F.left x) hy φ
      rw [a2r_principalDivisor_apply, a2r_principalDivisor_apply] at hc
      have ho : P.left.ord ψ (a2g_genPt F.left (F.left x)) = Y.left.ord φ (F.left x) := by
        simpa only [ψ, F, P, a2g_fst] using hc
      rw [hg] at ho
      rw [hp, mul_one, ho]
    · have hb : Order.coheight (F.left x) ≤ 1 := (flat_coheight_image_le F.left x).trans hx.le
      have hzero : Order.coheight (F.left x) = 0 := by
        by_contra hn
        exact hy (le_antisymm hb (Order.one_le_iff_ne_zero.mpr hn))
      have hgeneric : F.left x = genericPoint Y.left :=
        (a3y_eq_of_specializes ((genericPoint_spec Y.left).specializes (Set.mem_univ (F.left x)))
          (by rw [hzero, coheight_genericPoint])).symm
      have hs : P.left.ord ψ x = 0 := scheme_ord_ffHom_over_generic F.left
        (genericPoint_map_of_surjective F.left a2g_fst_surjective) x hgeneric φ
      rw [Scheme.ord_eq_zero_of_coheight_neq_one hy φ, hs, Int.cast_zero, zero_mul]
  · have hs := Scheme.ord_eq_zero_of_coheight_neq_one hx ψ
    rw [hs, Int.cast_zero]
    by_cases hp : ccm3_flatPullbackPrime F.left (F.left x) x = 0
    · rw [hp, mul_zero]
    · by_cases hy : Order.coheight (F.left x) = 1
      · exact (hx (ccm3_flatPullbackPrime_codimension F 1 (F.left x) hy x hp)).elim
      · rw [Scheme.ord_eq_zero_of_coheight_neq_one hy φ, Int.cast_zero, zero_mul]

/-- A projection inverse image of a principal divisor is zero in the total Chow quotient. -/
theorem projection_principalDivisor_ratAll
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [LocallyOfFiniteType Y.hom] [IsProjective Y.hom]
    (φ : Y.left.functionField) :
    ccm3_flatPullback (a2g_fst Y X)
      ((principalDivisor Y.left φ : AlgebraicCycle Y.left ℤ).mapRange
        (Int.cast : ℤ → ℚ) Int.cast_zero) ∈ a3i_ratAll (gagam_product Y X).left := by
  rw [projection_principalDivisor_pullback X Y φ]
  exact principalDivisor_mem_ratAll (gagam_product Y X) _

end HodgeLean.Foundations.Motives
