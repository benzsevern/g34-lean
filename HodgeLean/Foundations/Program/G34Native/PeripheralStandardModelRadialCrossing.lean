module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBlockPaths
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardCenteredCrossing

@[expose] public section

/-! # Annular crossing for the literal vertical model path -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The actual radial path acquires the positive inner boundary circle under
the actual twist. All path endpoints and the full punctured sphere are retained. -/
theorem peripheral_standard_model_radial_crossing {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) :
    ∃ q : Path (peripheralStandardBlockOuterPoint a b hab) (peripheralStandardBlockInnerPoint a b hab),
      (∀ t, (q t : OnePoint ℂ) = (peripheralStandardIntervalTwist n a b).sphere
        (peripheralStandardBlockRadialPath a b hab t)) ∧
      ((peripheralStandardBlockRadialPath a b hab).trans
        (peripheralStandardBlockInnerCircle a b hab)).Homotopic q := by
  let ri := peripheralIntervalInner (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)
  let ro := peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)
  let m := peripheralStandardIntervalCenter n a b
  let S := Set.range (fun j : Fin (n + 1) => (peripheralStandardMark n j : ℂ) - m)
  have hi : 0 < ri := (peripheral_standard_model_inner_radius a b hab).1
  have ho : 0 < ro := (peripheral_standard_model_outer_radius a b hab).1
  have hio : ri < ro := (peripheral_interval_radii _ _).2.1
  have hnorm (u : unitInterval) :
      ‖peripheralModelSegment (ro * Complex.I) (ri * Complex.I) u‖ =
        (1 - (u : ℝ)) * ro + (u : ℝ) * ri := by
    have he : peripheralModelSegment (ro * Complex.I) (ri * Complex.I) u =
        (((1 - (u : ℝ)) * ro + (u : ℝ) * ri : ℝ) : ℂ) * Complex.I := by
      dsimp [peripheralModelSegment]
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) ho.le)
        (mul_nonneg u.property.1 hi.le))]
  have hband (u : unitInterval) :
      ri ≤ (1 - (u : ℝ)) * ro + (u : ℝ) * ri ∧
      (1 - (u : ℝ)) * ro + (u : ℝ) * ri ≤ ro := by
    have h0 := mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr hio.le)
    have h1 := mul_nonneg u.property.1 (sub_nonneg.mpr hio.le)
    constructor <;> nlinarith
  have hav (u : unitInterval) : peripheralModelSegment (ro * Complex.I) (ri * Complex.I) u ∉ S := by
    intro hu
    have hm := peripheral_standard_annulus_mark_set n a b _ hu
    rw [hnorm] at hm
    have hb := hband u
    rcases hm with hm | hm <;> linarith
  let x : {z : ℂ // z ∉ S} := ⟨ro * Complex.I, by
    simpa [peripheralModelSegment] using hav 0⟩
  let y : {z : ℂ // z ∉ S} := ⟨ri * Complex.I, by
    simpa [peripheralModelSegment] using hav 1⟩
  let p : Path x y := {
    toFun := fun u => ⟨peripheralModelSegment (ro * Complex.I) (ri * Complex.I) u, hav u⟩
    continuous_toFun := by apply Continuous.subtype_mk; unfold peripheralModelSegment; fun_prop
    source' := by apply Subtype.ext; simp [peripheralModelSegment, x]
    target' := by apply Subtype.ext; simp [peripheralModelSegment, y] }
  let J := peripheralStandardCenteredInclusion n a b
  obtain ⟨q, c, hq, hc, hh⟩ := peripheral_standard_centered_crossing n a b p
    (by
      intro u
      change ri ≤ ‖peripheralModelSegment (ro * Complex.I) (ri * Complex.I) u‖ ∧
        ‖peripheralModelSegment (ro * Complex.I) (ri * Complex.I) u‖ ≤ ro
      rw [hnorm]
      exact hband u)
    (by change ro ≤ ‖(ro : ℂ) * Complex.I‖; simp [norm_mul, abs_of_pos ho])
    (by change ‖(ri : ℂ) * Complex.I‖ ≤ ri; simp [norm_mul, abs_of_pos hi])
  have ex : peripheralStandardBlockOuterPoint a b hab = J x := by
    apply Subtype.ext
    change ((m + ro * Complex.I : ℂ) : OnePoint ℂ) = ((ro * Complex.I + m : ℂ) : OnePoint ℂ)
    congr 1
    ring
  have ey : peripheralStandardBlockInnerPoint a b hab = J y := by
    apply Subtype.ext
    change ((m + ri * Complex.I : ℂ) : OnePoint ℂ) = ((ri * Complex.I + m : ℂ) : OnePoint ℂ)
    congr 1
    ring
  have ep : (p.map J.continuous).cast ex ey = peripheralStandardBlockRadialPath a b hab := by
    apply Path.ext
    funext u
    apply Subtype.ext
    change ((peripheralModelSegment (ro * Complex.I) (ri * Complex.I) u + m : ℂ) : OnePoint ℂ) =
      (peripheralModelSegment (m + ro * Complex.I) (m + ri * Complex.I) u : OnePoint ℂ)
    congr 1
    dsimp [peripheralModelSegment]
    ring
  have ec : c.cast ey ey = peripheralStandardBlockInnerCircle a b hab := by
    apply Path.ext
    funext u
    apply Subtype.ext
    change (c u : OnePoint ℂ) = (peripheralStandardGapCirclePoint n a b ri u : OnePoint ℂ)
    rw [hc u]
    apply congrArg ((↑) : ℂ → OnePoint ℂ)
    change Complex.exp ((((u : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) *
      ((ri : ℂ) * Complex.I) + m = _
    dsimp [peripheralStandardGapCirclePoint, m]
    ring
  refine ⟨q.cast ex ey, ?_, ?_⟩
  · intro u
    have hv := congrArg (fun k : Path (peripheralStandardBlockOuterPoint a b hab)
      (peripheralStandardBlockInnerPoint a b hab) => k u) ep
    change J (p u) = peripheralStandardBlockRadialPath a b hab u at hv
    change (q u : OnePoint ℂ) = _
    rw [← hv]
    exact hq u
  · have h := hh.pathCast ex ey
    rw [Path.cast_trans _ _ ex ey ey, ep, ec] at h
    exact h

end HodgeLean.Foundations.Program.G34Native
