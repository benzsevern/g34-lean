module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHalfplanePathHomotopy

@[expose] public section

/-! # Detours that may run along regular real intervals -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Two paths in the same weak half-plane are homotopic in the complement of
real punctures. A small imaginary bump supplies a common strict interior path. -/
theorem peripheral_weak_halfplane_paths_homotopic (A : Set ℂ)
    (hA : ∀ z ∈ A, z.im = 0) {x y : {z : ℂ // z ∉ A}}
    (γ δ : Path x y) (ε : ℝ) (hε : ε ≠ 0)
    (hγ : ∀ t : unitInterval, 0 ≤ ε * (γ t : ℂ).im)
    (hδ : ∀ t : unitInterval, 0 ≤ ε * (δ t : ℂ).im) :
    γ.Homotopic δ := by
  let f (t : unitInterval) : ℂ :=
    (γ t : ℂ) + ((ε * (t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I
  have hf (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) : 0 < ε * (f t).im := by
    have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (by
      intro h; exact ht0 (Subtype.ext h.symm))
    have h1 : 0 < 1 - (t : ℝ) := sub_pos.mpr
      (lt_of_le_of_ne t.property.2 (by intro h; exact ht1 (Subtype.ext h)))
    have hh := mul_pos (sq_pos_of_ne_zero hε) (mul_pos h0 h1)
    have hg := hγ t
    dsimp [f]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    nlinarith
  have hav (t : unitInterval) : f t ∉ A := by
    by_cases ht0 : t = 0
    · simpa [f, ht0] using (γ 0).2
    by_cases ht1 : t = 1
    · simpa [f, ht1] using (γ 1).2
    intro hz
    have him := hA _ hz
    have hpos := hf t ht0 ht1
    rw [him, mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  let p : Path x y := {
    toFun := fun t => ⟨f t, hav t⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      dsimp [f]
      fun_prop
    source' := by apply Subtype.ext; simp [f]
    target' := by apply Subtype.ext; simp [f] }
  exact (peripheral_halfplane_paths_homotopic A hA γ p ε hγ hf).trans
    (peripheral_halfplane_paths_homotopic A hA δ p ε hδ hf).symm

end HodgeLean.Foundations.Program.G34Native
