module

public import HodgeLean.Foundations.Motives.CorrespondenceDescent
public import HodgeLean.Foundations.Motives.CorrespondenceIsoPullback
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionDivisors

@[expose] public section

/-! # Principal divisors inside total rational equivalence
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Curves
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- The component on the generic point of an integral scheme is the whole scheme. -/
theorem cycleComponent_generic_isIso (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] :
    IsIso (cycleComponentι X (genericPoint X)) := by
  apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
  rw [a2g_ker_eq_primeIdeal, a3m_cycleComponentι_genericPoint,
    a2g_primeIdeal_genericPoint_eq_bot]

/-- Every principal cycle of a nonzero rational function belongs to total rational equivalence. -/
theorem principalCycle_mem_ratAll (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (w : X.left) (φ : (cycleComponent X.left w).functionField) (hφ : φ ≠ 0) :
    a2_principalCycle X.left ℚ w φ ∈ a3i_ratAll X.left := by
  classical
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  letI : IsNoetherian X.left := ⟨⟩
  let ψ : (z : X.left) → (cycleComponent X.left z).functionField :=
    Function.update (fun z => (0 : (cycleComponent X.left z).functionField)) w φ
  have hψ : ψ w = φ := Function.update_self _ _ _
  have h := a3z_sum_principal_mem X {w} (fun _ => 1) ψ (by
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    rw [hψ]
    exact hφ)
  rw [Finset.sum_singleton, hψ] at h
  have he : (a2_principalCycle X.left ℚ w φ).mapRange ((1 : ℚ) * ·) (mul_zero 1) =
      a2_principalCycle X.left ℚ w φ := by
    ext x
    simp only [Function.locallyFinsuppWithin.mapRange_apply, one_mul]
  exact he ▸ h

/-- A principal divisor on an integral variety is zero modulo total rational equivalence.
Source: Fulton, Intersection Theory, second edition, §1.3. -/
theorem principalDivisor_mem_ratAll (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (φ : X.left.functionField) :
    (principalDivisor X.left φ : AlgebraicCycle X.left ℤ).mapRange
      (Int.cast : ℤ → ℚ) Int.cast_zero ∈ a3i_ratAll X.left := by
  classical
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  letI : IsNoetherian X.left := ⟨⟩
  by_cases hφ : φ = 0
  · subst φ
    have hz : (principalDivisor X.left 0 : AlgebraicCycle X.left ℤ).mapRange
        (Int.cast : ℤ → ℚ) Int.cast_zero = 0 := by
      ext x
      change ((principalDivisor X.left 0 : AlgebraicCycle X.left ℤ) x : ℚ) = 0
      rw [a2r_principalDivisor_apply, Scheme.ord_zero]
      rfl
    rw [hz]
    exact zero_mem _
  let W := a2r_component X (genericPoint X.left)
  let i : W ⟶ X := Over.homMk (cycleComponentι X.left (genericPoint X.left)) rfl
  letI : IsIso ((Over.forget (Spec ↧ℂ)).map i) := by
    change IsIso (cycleComponentι X.left (genericPoint X.left))
    exact cycleComponent_generic_isIso X.left
  letI : IsIso i := isIso_of_reflects_iso i (Over.forget (Spec ↧ℂ))
  have hd := genericPoint_map_of_surjective (inv i).left (inv i).left.homeomorph.surjective
  have he : Order.height (genericPoint W.left) = Order.height (genericPoint X.left) := by
    have h := a2r_height_cycleComponentι X.left (genericPoint X.left)
      (genericPoint (cycleComponent X.left (genericPoint X.left)))
    rw [a3m_cycleComponentι_genericPoint] at h
    exact h.symm
  obtain ⟨ψ, hψ, hpush⟩ := a2r_pushforward_principal_of_height_eq (inv i) hd he hφ
  have hcomp : (inv i).left ≫ i.left = 𝟙 X.left :=
    congrArg (fun f : X ⟶ X => f.left) (IsIso.inv_hom_id i)
  have hcycle : a2_principalCycle X.left ℚ (genericPoint X.left) ψ =
      (principalDivisor X.left φ : AlgebraicCycle X.left ℤ).mapRange
        (Int.cast : ℤ → ℚ) Int.cast_zero := by
    unfold a2_principalCycle
    change (a1p_pushforward i.left (principalDivisor W.left ψ : AlgebraicCycle W.left ℤ)).mapRange
      (Int.cast : ℤ → ℚ) Int.cast_zero = _
    rw [← hpush, ← a1p_pushforward_comp, a2r_pushforward_congr hcomp, a1p_pushforward_id]
  exact hcycle ▸ principalCycle_mem_ratAll X (genericPoint X.left) ψ hψ

end HodgeLean.Foundations.Motives
