module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalFixedDisks
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAffineComparison

@[expose] public section

/-! # Small fixed circles for every finite standard generator -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Each finite standard generator has a circle representative in the fixed eighth-unit disk.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1, annular support;
`RiemannRochTop_cut_inverse_positive_circle`. -/
theorem peripheral_standard_finite_fixed_circle (n : ℕ) (a b i : Fin (n + 1)) :
    ∃ (z : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)})
      (k : Path (peripheralStandardBase n) z) (c : Path z z),
      (∀ t, (peripheralStandardIntervalTwist n a b).sphere (c t : OnePoint ℂ) = c t) ∧
      FundamentalGroup.fromPath ⟦k.trans (c.trans k.symm)⟧ =
        peripheralStandardTuple n i.castSucc := by
  obtain ⟨p, q, α, d, β, hα, hd, hβ, hp, hq, hcut⟩ :=
    peripheral_standard_cut_representatives n i
  have hiso (v : ℂ) (hv : v ∈ Set.range (peripheralStandardAffineMark n))
      (hdist : |v.re - (peripheralStandardAffineMark n i).re| < (1 / 8 : ℝ)) :
      v = peripheralStandardAffineMark n i :=
    peripheral_standard_affine_strip_isolates n i v hv (by linarith)
  have ho : ∀ v ∈ Set.range (peripheralStandardAffineMark n),
      (peripheralStandardAffineBase n : ℂ).re = v.re →
        (peripheralStandardAffineBase n : ℂ).im < v.im := by
    rintro v ⟨j, rfl⟩ _
    rw [peripheral_standard_affine_mark_im]
    norm_num [peripheralStandardAffineBase, mr_basePoint, mr_centre]
  obtain ⟨p', q', α', d', β', hα', hd', hβ', hp', hq'⟩ :=
    RiemannRochTop_cut_crossing_paths (Set.range (peripheralStandardAffineMark n))
      (Set.finite_range _) (peripheralStandardAffineMark n i) (1 / 8) (by norm_num)
      hiso (peripheralStandardAffineBase n) ho
  have H := RiemannRochTop_cut_loops_homotopic
    (Set.range (peripheralStandardAffineMark n)) (Set.finite_range _)
    (peripheralStandardAffineMark n i) ⟨i, rfl⟩ (3 / 4) (by norm_num)
    (peripheral_standard_affine_strip_isolates n i) α' d' β' α d β
    hα' (fun t => ⟨by have := (hd' t).1; linarith, (hd' t).2⟩) hβ'
    hα hd hβ (Or.inl ⟨hp', hp⟩) (Or.inr ⟨hq', hq⟩)
  have hcut' : FundamentalGroup.fromPath ⟦(α'.trans d').trans β'⟧ =
      (peripheralStandardAffineTuple n i)⁻¹ :=
    (congrArg FundamentalGroup.fromPath (Quotient.sound H)).trans hcut
  obtain ⟨w, hw0, hw, _, y, k, c, _, hc, hclass⟩ :=
    RiemannRochTop_cut_inverse_positive_circle (Set.range (peripheralStandardAffineMark n))
      (Set.finite_range _) (peripheralStandardAffineMark n i) ⟨i, rfl⟩ (1 / 8)
      (by norm_num) hiso α' d' β' hα' hd' hβ' hp' hq'
  have hclass' : FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧ =
      peripheralStandardAffineTuple n i := by
    rw [hclass, hcut', inv_inv]
  obtain ⟨J, hJ⟩ := peripheral_standard_affine_homeomorph n
  have hbase := peripheral_standard_affine_base_map n J hJ
  let k' := (k.map J.continuous).cast hbase.symm rfl
  let c' := c.map J.continuous
  refine ⟨J y, k', c', ?_, ?_⟩
  · intro t
    have hcoord : (c' t : OnePoint ℂ) =
        (((peripheralStandardMark n i : ℂ) +
          Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (-w) : ℂ) : OnePoint ℂ) := by
      change (J (c t) : OnePoint ℂ) = _
      rw [hJ, hc]
      apply congrArg ((↑) : ℂ → OnePoint ℂ)
      dsimp [peripheralStandardAffineMark]
      ring
    rw [hcoord]
    apply peripheral_standard_interval_twist_fixed_disk n a b i
    simpa only [add_sub_cancel_left, norm_mul, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      zero_mul, sub_zero, Real.exp_zero, norm_neg, one_mul] using hw.le
  · exact (peripheral_stem_circle_mapOfEq k c ⟨J, J.continuous⟩ hbase).trans
      ((congrArg (FundamentalGroup.mapOfEq ⟨J, J.continuous⟩ hbase) hclass').trans
        (peripheral_standard_affine_tuple_map n J hJ hbase i))

end HodgeLean.Foundations.Program.G34Native
