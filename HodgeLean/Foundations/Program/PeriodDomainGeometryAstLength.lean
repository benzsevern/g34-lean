module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryDefs

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped UpperHalfPlane ENNReal
namespace HodgeLean.Foundations.Program

/-- Hyperbolic displacement is bounded by a continuous majorant of the infinitesimal speed.
Source: do Carmo, Riemannian Geometry, Chapter 7. -/
theorem PeriodDomainGeometryAst_hyperbolic_length (c : ℝ → ℍ) (c' : ℝ → ℂ) (b : ℝ → ℝ)
    (hc : ContinuousOn c (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ (c s : ℂ)) (c' t) (Icc 0 1) t)
    (hb : ContinuousOn b (Icc 0 1))
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖c' t‖ / (c t).im ≤ b t) :
    dist (c 0) (c 1) ≤ ∫ t in (0 : ℝ)..1, b t := by
  have hint : IntervalIntegrable b volume 0 1 := hb.intervalIntegrable_of_Icc zero_le_one
  have hmem (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : Icc (0 : ℝ) 1 ∈ 𝓝[>] x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2), self_mem_nhdsWithin]
      with y hy hyx
    exact ⟨hx.1.trans hyx.le, hy.le⟩
  have hB : ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..x, b t) (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' hint
      (by simp : (0 : ℝ) ∈ uIcc 0 1)
  have hB' : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..x, b t) (b x) (Ici x) x := by
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hi : IntervalIntegrable b volume 0 x := hint.mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hx.2.le)
    exact intervalIntegral.integral_hasDerivWithinAt_right hi
      ⟨Icc 0 1, hmem x hx, hb.aestronglyMeasurable measurableSet_Icc⟩
      ((hb x hx').mono_of_mem_nhdsWithin (hmem x hx))
  have hbound : ∀ x ∈ Ico (0 : ℝ) 1, ∀ r, b x < r →
      ∃ᶠ y in 𝓝[>] x, slope (fun t ↦ dist (c 0) (c t)) x y < r := by
    intro x hx r hr
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hdright := (hd x hx').mono_of_mem_nhdsWithin (hmem x hx)
    have hslope : Tendsto (slope (fun t ↦ (c t : ℂ)) x) (𝓝[>] x) (𝓝 (c' x)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (by simp : x ∉ Ioi x)).mp hdright
    have hden : Tendsto (fun y ↦ Real.sqrt ((c x).im * (c y).im)) (𝓝[>] x) (𝓝 (c x).im) := by
      have h := ((tendsto_const_nhds (x := (c x).im)).mul
        (Complex.continuous_im.continuousAt.tendsto.comp hdright.continuousWithinAt)).sqrt
      simpa only [Function.comp_def, UpperHalfPlane.coe_im, Real.sqrt_mul_self (c x).im_pos.le] using h
    have hlim := hslope.norm.div hden (c x).im_ne_zero
    have hev : ∀ᶠ y in 𝓝[>] x,
        ‖slope (fun t ↦ (c t : ℂ)) x y‖ / Real.sqrt ((c x).im * (c y).im) < r :=
      hlim.eventually (gt_mem_nhds ((hle x hx').trans_lt hr))
    apply Filter.Eventually.frequently
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hxy
    have hxy' : 0 < y - x := sub_pos.mpr hxy
    have htri : dist (c 0) (c y) - dist (c 0) (c x) ≤ dist (c x) (c y) := by
      linarith [dist_triangle (c 0) (c x) (c y)]
    have hs : ‖slope (fun t ↦ (c t : ℂ)) x y‖ = ‖(c y : ℂ) - (c x : ℂ)‖ / (y - x) := by
      simp only [slope_def_module, vsub_eq_sub, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hxy', div_eq_mul_inv, mul_comm]
    refine lt_of_le_of_lt ?_ hy
    rw [hs, slope_def_field]
    calc
      (dist (c 0) (c y) - dist (c 0) (c x)) / (y - x) ≤ dist (c x) (c y) / (y - x) :=
        div_le_div_of_nonneg_right htri hxy'.le
      _ ≤ (dist (c x : ℂ) (c y : ℂ) / Real.sqrt ((c x).im * (c y).im)) / (y - x) :=
        div_le_div_of_nonneg_right (UpperHalfPlane.dist_le_dist_coe_div_sqrt (c x) (c y)) hxy'.le
      _ = _ := by rw [dist_eq_norm, norm_sub_rev]; ring
  have h := image_le_of_liminf_slope_right_le_deriv_boundary
    (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hc)) (by simp : dist (c 0) (c 0) ≤ ∫ t in (0 : ℝ)..0, b t)
    hB hB' hbound (by simp : (1 : ℝ) ∈ Icc 0 1)
  exact h

/-- The complex-coordinate version of the hyperbolic length bound.
Source: do Carmo, Riemannian Geometry, Chapter 7. -/
theorem PeriodDomainGeometryAst_poincare_le_integral
    (c c' : ℝ → ℂ) (b : ℝ → ℝ)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (c t).im)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (c' t) (Icc 0 1) t)
    (hb : ContinuousOn b (Icc 0 1))
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖c' t‖ / (c t).im ≤ b t) :
    edist (⟨c 0, hpos 0 (by simp)⟩ : ℍ) (⟨c 1, hpos 1 (by simp)⟩ : ℍ) ≤
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, b t) := by
  classical
  let C : ℝ → ℍ := fun t ↦ if h : 0 < (c t).im then ⟨c t, h⟩ else ⟨Complex.I, by simp⟩
  have hC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (C t : ℂ) = c t := by
    simp only [C, dif_pos (hpos t ht)]
  have hdC : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ (C s : ℂ)) (c' t) (Icc 0 1) t := by
    intro t ht
    apply (hd t ht).congr_of_eventuallyEq _ (hC t ht)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hC s hs
  have hc : ContinuousOn C (Icc 0 1) :=
    UpperHalfPlane.isEmbedding_coe.continuousOn_iff.mpr fun t ht ↦ (hdC t ht).continuousWithinAt
  have hleC : ∀ t ∈ Icc (0 : ℝ) 1, ‖c' t‖ / (C t).im ≤ b t := by
    intro t ht
    change ‖c' t‖ / (C t : ℂ).im ≤ b t
    rw [hC t ht]
    exact hle t ht
  have h := PeriodDomainGeometryAst_hyperbolic_length C c' b hc hdC hb hleC
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  simpa only [C, dif_pos (hpos 0 (by simp)), dif_pos (hpos 1 (by simp))] using h

end HodgeLean.Foundations.Program
