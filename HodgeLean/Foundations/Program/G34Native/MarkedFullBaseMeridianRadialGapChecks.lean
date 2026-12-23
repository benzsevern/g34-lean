module
-- shake: keep-all

import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianRadialGap
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianCollapse
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianBranchTrack
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open MarkedPlumbingAtlasDefs MarkedFullBaseTransportedSlits
open MarkedFullBaseGlobalSheet (referenceParameter)
open HodgeLean.Foundations.Program

private def referenceScales (k : Fin 17) : ℂ :=
  ((markedRootPlumbingRadius : ℂ) * referenceParameter.val k) ^ markedRootPlumbingExponent k

private theorem referenceScales_norm_le (k : Fin 17) : ‖referenceScales k‖ ≤ 1 := by
  change ‖((1 : ℂ) * referenceParameter.val k) ^ markedRootPlumbingExponent k‖ ≤ 1
  rw [one_mul, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (referenceParameter.property k).2.le

private theorem referenceScales_ne (k : Fin 17) : referenceScales k ≠ 0 := by
  change ((1 : ℂ) * referenceParameter.val k) ^ markedRootPlumbingExponent k ≠ 0
  rw [one_mul]
  exact pow_ne_zero _ (norm_pos_iff.mp (referenceParameter.property k).1)

-- Supply havoid for the actual moving and stationary powered reference labels.
private theorem reference_support_gap_of_off_center (k : Fin 17) (i j : Fin 20)
    (hi : k ∈ plumbingChain i) (hj : k ∉ plumbingChain j)
    (hy : MarkedFullBaseChart.position referenceParameter j ≠
      plumbingPosition referenceScales (plumbingCenter k) ((plumbingChain i).takeWhile (· != k))) :
    let c := plumbingPosition referenceScales (plumbingCenter k)
      ((plumbingChain i).takeWhile (· != k))
    ‖MarkedFullBaseChart.position referenceParameter i - c‖ <
      ‖MarkedFullBaseChart.position referenceParameter j - c‖ := by
  dsimp only
  apply powered_meridian_support_gap _ _ _ hy
  intro u hu hnorm he
  let q := Function.update referenceScales k (referenceScales k * u)
  have hmem : q ∈ marked_plumbing_neighborhood := by
    apply Set.mem_iInter.mpr
    intro l
    change ‖q l‖ < (1001 / 1000 : ℝ)
    by_cases hl : l = k
    · subst l
      change ‖Function.update referenceScales k (referenceScales k * u) k‖ < _
      rw [Function.update_self, norm_mul]
      exact (mul_le_one₀ (referenceScales_norm_le k) (norm_nonneg _) hnorm).trans_lt
        (by norm_num)
    · change ‖Function.update referenceScales k (referenceScales k * u) l‖ < _
      rw [Function.update_of_ne hl]
      exact (referenceScales_norm_le l).trans_lt (by norm_num)
  have hnz (l : Fin 17) : q l ≠ 0 := by
    by_cases hl : l = k
    · subst l
      change Function.update referenceScales k (referenceScales k * u) k ≠ 0
      rw [Function.update_self]
      exact mul_ne_zero (referenceScales_ne k) hu
    · change Function.update referenceScales k (referenceScales k * u) l ≠ 0
      rw [Function.update_of_ne hl]
      exact referenceScales_ne l
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  apply hij (marked_plumbing_distinct ⟨q, hmem⟩ hnz _)
  change (plumbingPosition q i.val (plumbingChain i) : OnePoint ℂ) =
    (plumbingPosition q j.val (plumbingChain j) : OnePoint ℂ)
  apply congrArg OnePoint.some
  rw [powered_coordinate_branch_track, powered_coordinate_branch_track, if_pos hi, if_neg hj]
  exact he

-- Supply the remaining hy binder with the same reference positions.
example (k : Fin 17) (i j : Fin 20)
    (hi : k ∈ plumbingChain i) (hj : k ∉ plumbingChain j) :
    let c := plumbingPosition referenceScales (plumbingCenter k)
      ((plumbingChain i).takeWhile (· != k))
    ‖MarkedFullBaseChart.position referenceParameter i - c‖ <
      ‖MarkedFullBaseChart.position referenceParameter j - c‖ := by
  apply reference_support_gap_of_off_center k i j hi hj
  have hseparate := plumbing_positions_ne_at_single_collapse referenceScales k i j
    (fun l ↦ (referenceScales_norm_le l).trans (by norm_num))
    (fun l _ ↦ referenceScales_ne l) hi hj
  have hmove := powered_coordinate_branch_track referenceScales k 0 i
  have hstay := powered_coordinate_branch_track referenceScales k 0 j
  dsimp only at hmove hstay
  rw [mul_zero, if_pos hi, zero_mul, add_zero] at hmove
  rw [mul_zero, if_neg hj] at hstay
  rw [hmove, hstay] at hseparate
  exact hseparate.symm

end HodgeLean.Foundations.Program.G34Native
