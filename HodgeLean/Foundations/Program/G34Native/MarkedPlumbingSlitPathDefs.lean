module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedInteriorSmoothingDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlasDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedSmoothingAtlasDefs
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

set_option maxHeartbeats 400000 in
/-- The affine segment from the all-ones reference to a parameter of the marked slit.
Source: The coordinate bounds in `marked_plumbing_configuration_trivialization_aux`
and Mathlib `Path.segment`. -/
def markedPlumbingSlitPath (e : Fin 17 → ℕ)
    (h₁ : (1 : Fin 17 → ℂ) ∈ Slit e) (t : ↥(Slit e)) : Path ⟨1, h₁⟩ t := by
  let p := Path.segment (1 : Fin 17 → ℂ) t.val
  have hp (u : unitInterval) : p u ∈ Slit e := by
    change (fun j ↦ p u j ^ e j) ∈ marked_plumbing_neighborhood ∧
      ∀ j, 0 < (p u j).re
    have hcoord (j : Fin 17) :
        p u j = (1 - (u : ℝ)) • (1 : ℂ) + (u : ℝ) • t.val j := by
      simp only [p, Path.segment_apply, AffineMap.lineMap_apply_module,
        Pi.add_apply, Pi.smul_apply, Pi.one_apply]
    have hu₀ : 0 ≤ (u : ℝ) := u.property.1
    have hu₁ : (u : ℝ) ≤ 1 := u.property.2
    constructor
    · apply Set.mem_iInter.mpr
      intro j
      have ht : ‖t.val j ^ e j‖ < (1001 / 1000 : ℝ) :=
        Set.mem_iInter.mp t.property.1 j
      change ‖p u j ^ e j‖ < (1001 / 1000 : ℝ)
      rw [norm_pow] at ht ⊢
      have hnorm : ‖p u j‖ ≤ max 1 ‖t.val j‖ := calc
        ‖p u j‖ ≤ (1 - (u : ℝ)) * 1 + (u : ℝ) * ‖t.val j‖ := by
          rw [hcoord]
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu₀,
            abs_of_nonneg (sub_nonneg.mpr hu₁), norm_one] using
              norm_add_le ((1 - (u : ℝ)) • (1 : ℂ)) ((u : ℝ) • t.val j)
        _ ≤ (1 - (u : ℝ)) * max 1 ‖t.val j‖ + (u : ℝ) * max 1 ‖t.val j‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hu₁))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hu₀)
        _ = max 1 ‖t.val j‖ := by ring
      apply (pow_le_pow_left₀ (norm_nonneg _) hnorm _).trans_lt
      rcases le_total ‖t.val j‖ 1 with h | h
      · rw [max_eq_left h, one_pow]
        norm_num
      · rwa [max_eq_right h]
    · intro j
      have ht : 0 < (t.val j).re := t.property.2 j
      rw [hcoord, Complex.add_re, Complex.smul_re, Complex.smul_re, Complex.one_re]
      change 0 < (1 - (u : ℝ)) * 1 + (u : ℝ) * (t.val j).re
      by_cases hu : (u : ℝ) = 0
      · rw [hu]
        norm_num
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr hu₁) zero_le_one)
          (mul_pos (lt_of_le_of_ne hu₀ (Ne.symm hu)) ht)
  exact
    { toFun := fun u ↦ ⟨p u, hp u⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }

example (e : Fin 17 → ℕ) (h₁ : (1 : Fin 17 → ℂ) ∈ Slit e)
    (t : ↥(Slit e)) (u : unitInterval) :
    (markedPlumbingSlitPath e h₁ t u).val = Path.segment (1 : Fin 17 → ℂ) t.val u :=
  rfl

end HodgeLean.Foundations.Program.G34Native
