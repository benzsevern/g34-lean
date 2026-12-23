module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAffineComparison
public import HodgeLean.Foundations.Program.G34Native.PeripheralCircleConstructors

@[expose] public section

/-! # Positive lassos for the literal finite standard sphere classes -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The literal finite standard adjacent class has a positive peripheral lasso at its mark. -/
theorem peripheral_standard_finite_lasso (n : ℕ) (i : Fin (n + 1)) :
    ∃ L : PeripheralLasso (Set.range (peripheralStandardBranch n)) (peripheralStandardBase n)
        (peripheralStandardBranch n i.castSucc),
      FundamentalGroup.fromPath ⟦L.loop⟧ = peripheralStandardTuple n i.castSucc := by
  have hmark : peripheralStandardBranch n i.castSucc =
      ((peripheralStandardMark n i : ℂ) : OnePoint ℂ) := by
    simp [peripheralStandardBranch, i.isLt]
  rw [hmark]
  obtain ⟨J, hJ⟩ := peripheral_standard_affine_homeomorph n
  have hb := peripheral_standard_affine_base_map n J hJ
  obtain ⟨w, hw0, hw, hiso, y, k, c, hc, hclass⟩ := peripheral_standard_affine_positive_circle n i
  let k' := (k.map J.continuous).cast hb.symm rfl
  let c' := c.map J.continuous
  have hiso' : ∀ z : ℂ, ‖z‖ < (3 / 4 : ℝ) → z ≠ 0 →
      (((peripheralStandardMark n i : ℂ) + z : ℂ) : OnePoint ℂ) ∉
        Set.range (peripheralStandardBranch n) := by
    intro z hz hz0 hmem
    apply hiso (-z) (by simpa only [norm_neg] using hz) (neg_ne_zero.mpr hz0)
    apply (peripheral_standard_affine_mark_mem n _).mpr
    have heq : -(peripheralStandardAffineMark n i + -z) = (peripheralStandardMark n i : ℂ) + z := by
      dsimp [peripheralStandardAffineMark]
      ring
    rw [heq]
    exact hmem
  have hc' : ∀ t, (c' t : OnePoint ℂ) =
      (((peripheralStandardMark n i : ℂ) +
        Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (-w) : ℂ) : OnePoint ℂ) := by
    intro t
    change (J (c t) : OnePoint ℂ) = _
    rw [hJ, hc]
    apply congrArg ((↑) : ℂ → OnePoint ℂ)
    dsimp [peripheralStandardAffineMark]
    ring
  obtain ⟨L, hL⟩ := peripheral_affine_circle (Set.range (peripheralStandardBranch n))
    (peripheralStandardMark n i : ℂ) (3 / 4) hiso' (-w)
    (by simpa only [norm_neg] using hw) (neg_ne_zero.mpr hw0) k' c' hc'
  refine ⟨L, ?_⟩
  rw [hL]
  exact (peripheral_stem_circle_mapOfEq k c ⟨J, J.continuous⟩ hb).trans
    ((congrArg (FundamentalGroup.mapOfEq ⟨J, J.continuous⟩ hb) hclass).trans
      (peripheral_standard_affine_tuple_map n J hJ hb i))

#print axioms peripheral_standard_finite_lasso
end HodgeLean.Foundations.Program.G34Native
