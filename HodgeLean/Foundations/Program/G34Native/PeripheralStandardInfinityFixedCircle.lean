module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalFarRegion
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardOuterCircle
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAffineComparison
public import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationLast

@[expose] public section

/-! # A fixed circle for the last standard generator -/
set_option maxHeartbeats 400000
noncomputable section
open scoped unitInterval
namespace HodgeLean.Foundations.Program.G34Native

/-- The clockwise outer circle represents the infinity entry and lies outside the annulus.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1 and §9.1;
`RiemannRochTop_cut_family_outer_relation`. -/
theorem peripheral_standard_infinity_fixed_circle (n : ℕ) (a b : Fin (n + 1)) :
    ∃ (z : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)})
      (k : Path (peripheralStandardBase n) z) (c : Path z z),
      (∀ t, (peripheralStandardIntervalTwist n a b).sphere (c t : OnePoint ℂ) = c t) ∧
      FundamentalGroup.fromPath ⟦k.trans (c.trans k.symm)⟧ =
        peripheralStandardTuple n (Fin.last (n + 1)) := by
  obtain ⟨J, hJ⟩ := peripheral_standard_affine_homeomorph n
  have hbase := peripheral_standard_affine_base_map n J hJ
  obtain ⟨R, L, hR, hRL, hbound, x, k, c, hc, hclass⟩ := peripheral_standard_affine_outer_circle n
  have hL : 0 < L := by linarith
  let k' := (k.map J.continuous).cast hbase.symm rfl
  let c' := c.symm.map J.continuous
  have hmarks (i : Fin (n + 1)) : ‖(peripheralStandardMark n i : ℂ)‖ ≤ R := by
    have hi := hbound (peripheralStandardAffineMark n i) ⟨i, rfl⟩
    simpa only [peripheralStandardAffineMark, norm_neg] using hi
  refine ⟨J x, k', c', ?_, ?_⟩
  · intro t
    have hcoord : (c' t : OnePoint ℂ) = (-(c (σ t) : ℂ) : ℂ) := by
      change (J (c (σ t)) : OnePoint ℂ) = _
      rw [hJ]
    rw [hcoord]
    apply peripheral_standard_interval_twist_fixed_far n a b R hmarks
    rw [norm_neg, hc, norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, Real.exp_zero,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    exact hRL.le
  · have hm := peripheral_stem_circle_mapOfEq k c.symm ⟨J, J.continuous⟩ hbase
    change FundamentalGroup.fromPath ⟦k'.trans (c'.trans k'.symm)⟧ = _
    apply hm.trans
    rw [hclass, map_inv, map_list_prod, List.map_reverse, List.map_ofFn]
    change ((List.ofFn (fun i => FundamentalGroup.mapOfEq ⟨J, J.continuous⟩ hbase
      (peripheralStandardAffineTuple n i))).reverse.prod)⁻¹ = _
    simp only [peripheral_standard_affine_tuple_map n J hJ hbase]
    exact (peripheral_last_of_reverse_product (peripheralStandardTuple n)
      (peripheral_standard_tuple_product n)).symm

end HodgeLean.Foundations.Program.G34Native
