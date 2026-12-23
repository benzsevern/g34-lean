module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAffineComparison
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardOuterCircle
public import HodgeLean.Foundations.Program.G34Native.PeripheralCircleConstructors
public import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationLast

@[expose] public section

/-! # The positive infinity lasso of the literal standard tuple -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The literal last standard entry is the positive lasso at infinity, with the exact
based class determined by the reversed finite product. -/
theorem peripheral_standard_infinity_lasso (n : ℕ) :
    ∃ L : PeripheralLasso (Set.range (peripheralStandardBranch n)) (peripheralStandardBase n)
        (peripheralStandardBranch n (Fin.last (n + 1))),
      FundamentalGroup.fromPath ⟦L.loop⟧ = peripheralStandardTuple n (Fin.last (n + 1)) := by
  have hmark : peripheralStandardBranch n (Fin.last (n + 1)) = OnePoint.infty := by
    simp [peripheralStandardBranch]
  rw [hmark]
  obtain ⟨J, hJ⟩ := peripheral_standard_affine_homeomorph n
  have hb := peripheral_standard_affine_base_map n J hJ
  obtain ⟨R, L, hR, hRL, hbound, x, k, c, hc, hclass⟩ := peripheral_standard_affine_outer_circle n
  have hL : 0 < L := by linarith
  let k' := (k.map J.continuous).cast hb.symm rfl
  let c' := c.map J.continuous
  have hbound' : ∀ b : ℂ, (b : OnePoint ℂ) ∈ Set.range (peripheralStandardBranch n) →
      ‖b - 0‖ < 2 * R := by
    intro b hmem
    have hm : -b ∈ Set.range (peripheralStandardAffineMark n) :=
      (peripheral_standard_affine_mark_mem n (-b)).mpr (by simpa only [neg_neg] using hmem)
    have hh := hbound (-b) hm
    rw [norm_neg] at hh
    simpa only [sub_zero] using hh.trans_lt (by linarith : R < 2 * R)
  have hiso := RiemannRochTop_infinity_disk_avoids (Set.range (peripheralStandardBranch n))
    0 (2 * R) (by positivity) hbound'
  have hw : ‖(-(L : ℂ))⁻¹‖ < (2 * R)⁻¹ := by
    rw [norm_inv, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    exact inv_strictAnti₀ (by positivity : 0 < 2 * R) hRL
  have hw0 : -(L : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hL))
  have hc' : ∀ t, (c' t : OnePoint ℂ) =
      ((0 + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (-(L : ℂ)) : ℂ) : OnePoint ℂ) := by
    intro t
    change (J (c t) : OnePoint ℂ) = _
    rw [hJ, hc]
    apply congrArg ((↑) : ℂ → OnePoint ℂ)
    ring
  obtain ⟨M, hM⟩ := peripheral_infinity_circle (Set.range (peripheralStandardBranch n))
    0 ((2 * R)⁻¹) hiso (-(L : ℂ)) hw hw0 k' c' hc'
  refine ⟨M, ?_⟩
  rw [hM]
  have hm : FundamentalGroup.fromPath ⟦k'.trans (c'.symm.trans k'.symm)⟧ =
      FundamentalGroup.mapOfEq ⟨J, J.continuous⟩ hb
        (FundamentalGroup.fromPath ⟦(k.trans c.symm).trans k.symm⟧) := by
    simpa only [k', c', Path.map_symm] using
      peripheral_stem_circle_mapOfEq k c.symm ⟨J, J.continuous⟩ hb
  apply hm.trans
  rw [hclass, map_inv, map_list_prod, List.map_reverse, List.map_ofFn]
  change ((List.ofFn (fun i => FundamentalGroup.mapOfEq ⟨J, J.continuous⟩ hb
    (peripheralStandardAffineTuple n i))).reverse.prod)⁻¹ = _
  simp only [peripheral_standard_affine_tuple_map n J hJ hb]
  exact (peripheral_last_of_reverse_product (peripheralStandardTuple n)
    (peripheral_standard_tuple_product n)).symm

#print axioms peripheral_standard_infinity_lasso
end HodgeLean.Foundations.Program.G34Native
