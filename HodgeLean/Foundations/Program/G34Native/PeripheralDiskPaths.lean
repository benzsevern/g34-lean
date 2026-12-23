module

public import Mathlib.Analysis.Complex.Convex

@[expose] public section

/-! # Paths between offsets in a punctured coordinate disk -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- Any two nonzero offsets in the same open disk can be joined inside that punctured disk. -/
theorem peripheral_punctured_disk_path {R : ℝ} {w v : ℂ}
    (hw : ‖w‖ < R) (hv : ‖v‖ < R) (hw0 : w ≠ 0) (hv0 : v ≠ 0) :
    Nonempty (Path (⟨w, hw, hw0⟩ : {z : ℂ // ‖z‖ < R ∧ z ≠ 0}) ⟨v, hv, hv0⟩) := by
  let ρ : ℝ := max ‖w‖ ‖v‖
  have hρ : 0 < ρ := (norm_pos_iff.mpr hw0).trans_le (le_max_left _ _)
  have hρR : ρ < R := max_lt hw hv
  let m : ℂˣ → ℝ := fun z => min 1 (ρ / ‖(z : ℂ)‖)
  have hm : ∀ z, 0 < m z := fun z =>
    lt_min zero_lt_one (div_pos hρ (norm_pos_iff.mpr z.ne_zero))
  have hbound : ∀ z, ‖(m z : ℂ) * (z : ℂ)‖ ≤ ρ := by
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hm z)]
    have h := min_le_right (1 : ℝ) (ρ / ‖(z : ℂ)‖)
    exact (le_div_iff₀ (norm_pos_iff.mpr z.ne_zero)).mp h
  let f : C(ℂˣ, {z : ℂ // ‖z‖ < R ∧ z ≠ 0}) :=
    ⟨fun z => ⟨(m z : ℂ) * (z : ℂ), (hbound z).trans_lt hρR,
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (hm z).ne') z.ne_zero⟩, by
      apply Continuous.subtype_mk
      have hc : Continuous (fun z : ℂˣ => ‖(z : ℂ)‖) := continuous_norm.comp Units.continuous_val
      have hmC : Continuous m := continuous_const.min
        (continuous_const.div hc (fun z => norm_ne_zero_iff.mpr z.ne_zero))
      exact (Complex.continuous_ofReal.comp hmC).mul Units.continuous_val⟩
  let a : ℂˣ := Units.mk0 w hw0
  let b : ℂˣ := Units.mk0 v hv0
  have ha : f a = ⟨w, hw, hw0⟩ := by
    apply Subtype.ext
    change ((min 1 (ρ / ‖w‖) : ℝ) : ℂ) * w = w
    rw [min_eq_left ((le_div_iff₀ (norm_pos_iff.mpr hw0)).mpr (by
      simpa only [one_mul] using le_max_left ‖w‖ ‖v‖))]
    simp only [Complex.ofReal_one, one_mul]
  have hb : f b = ⟨v, hv, hv0⟩ := by
    apply Subtype.ext
    change ((min 1 (ρ / ‖v‖) : ℝ) : ℂ) * v = v
    rw [min_eq_left ((le_div_iff₀ (norm_pos_iff.mpr hv0)).mpr (by
      simpa only [one_mul] using le_max_right ‖w‖ ‖v‖))]
    simp only [Complex.ofReal_one, one_mul]
  exact ⟨((PathConnectedSpace.somePath a b).map f.continuous).cast ha.symm hb.symm⟩

#print axioms peripheral_punctured_disk_path

end HodgeLean.Foundations.Program.G34Native
