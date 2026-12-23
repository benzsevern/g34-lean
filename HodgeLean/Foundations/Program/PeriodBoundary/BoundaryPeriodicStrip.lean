module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! # Derivative estimates for bounded periodic holomorphic strip maps -/
noncomputable section
open Set Metric
namespace HodgeLean.Foundations.Program

/-- Cauchy's derivative bound on a smaller horizontal strip.
Source: Ahlfors, Complex Analysis, ch. 4, Cauchy estimates; Schmid,
Invent. Math. 22 (1973), (8.17), the bounded-strip argument. -/
theorem boundary_strip_deriv_bound (f : ℂ → ℂ) (h r M : ℝ) (hr : 0 < r)
    (hf : DifferentiableOn ℂ f {w : ℂ | |w.im| < h})
    (hb : ∀ w : ℂ, |w.im| < h → ‖f w‖ ≤ M)
    (z : ℂ) (hz : |z.im| < h - r) : ‖deriv f z‖ ≤ 2 * M / r := by
  have hball : ball z r ⊆ {w : ℂ | |w.im| < h} := by
    intro w hw
    have hd : ‖w - z‖ < r := mem_ball_iff_norm.mp hw
    have hi : |w.im| ≤ ‖w - z‖ + |z.im| := by
      calc
        _ = |(w - z).im + z.im| := by simp
        _ ≤ |(w - z).im| + |z.im| := abs_add_le _ _
        _ ≤ ‖w - z‖ + |z.im| := add_le_add (Complex.abs_im_le_norm _) le_rfl
    change |w.im| < h
    linarith
  have hmaps : MapsTo f (ball z r) (closedBall (f z) (2 * M)) := by
    intro w hw
    change dist (f w) (f z) ≤ 2 * M
    rw [dist_eq_norm]
    calc
      _ ≤ ‖f w‖ + ‖f z‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hb w (hball hw)) (hb z (by linarith))
      _ = _ := by ring
  exact Complex.norm_deriv_le_div_of_mapsTo_ball (hf.mono hball) hmaps hr

#print axioms boundary_strip_deriv_bound

/-- Periodicity contracts a derivative bound by a factor of two after
shrinking a horizontal strip by four units.
Source: Schmid, Invent. Math. 22 (1973), (8.17), a weaker quantitative
version obtained from Cauchy estimates and the mean value theorem. -/
theorem boundary_periodic_strip_deriv_contraction (f : ℂ → ℂ) (h C : ℝ) (hC : 0 ≤ C)
    (hf : DifferentiableOn ℂ f {w : ℂ | |w.im| < h}) (hper : Function.Periodic f 1)
    (hb : ∀ w : ℂ, |w.im| < h → ‖deriv f w‖ ≤ C)
    (z : ℂ) (hz : |z.im| < h - 4) : ‖deriv f z‖ ≤ C / 2 := by
  let g := deriv f
  have hSo : IsOpen {w : ℂ | |w.im| < h} :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  have hg : DifferentiableOn ℂ g {w : ℂ | |w.im| < h} := hf.deriv hSo
  have hout : ∀ w : ℂ, |w.im| < h - 4 → |w.im| < h := fun _ hw ↦ by linarith
  have hgAt : ∀ w : ℂ, |w.im| < h - 4 → DifferentiableAt ℂ g w :=
    fun w hw ↦ (hg w (hout w hw)).differentiableAt (hSo.mem_nhds (hout w hw))
  have hgg : ∀ w : ℂ, |w.im| < h - 4 → ‖deriv g w‖ ≤ C / 2 := by
    intro w hw
    have hh := boundary_strip_deriv_bound g h 4 C (by norm_num) hg hb w hw
    linarith
  have hconv : Convex ℝ {w : ℂ | |w.im| < h - 4} := by
    convert (convex_ball (0 : ℝ) (h - 4)).linear_preimage Complex.imCLM.toLinearMap using 1 <;>
      ext w <;> simp [Metric.ball, Real.dist_eq]
  have hz1 : |(z + 1).im| < h - 4 := by simpa using hz
  have hseg : segment ℝ z (z + 1) ⊆ {w : ℂ | |w.im| < h - 4} :=
    hconv.segment_subset hz hz1
  have hsegball : segment ℝ z (z + 1) ⊆ closedBall z 1 :=
    (convex_closedBall z 1).segment_subset (by simp) (by simp [dist_eq_norm])
  let F := fun w : ℂ ↦ f w - (w - z) * g z
  have hFd : ∀ w ∈ segment ℝ z (z + 1), HasDerivAt F (g w - g z) w := by
    intro w hw
    have hwS := hout w (hseg hw)
    have hfd := (hf w hwS).differentiableAt (hSo.mem_nhds hwS)
    convert! hfd.hasDerivAt.sub (((hasDerivAt_id w).sub_const z).mul_const (g z)) using 1 <;>
      simp [F, g]
  have hFb : ∀ w ∈ segment ℝ z (z + 1), ‖deriv F w‖ ≤ C / 2 := by
    intro w hw
    rw [(hFd w hw).deriv]
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le hgAt hgg hconv hz (hseg hw)
    have hd : ‖w - z‖ ≤ 1 := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp (hsegball hw)
    calc
      _ ≤ (C / 2) * ‖w - z‖ := hh
      _ ≤ (C / 2) * 1 := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := mul_one _
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw ↦ (hFd w hw).differentiableAt) hFb (convex_segment (𝕜 := ℝ) z (z + 1))
    (left_mem_segment ℝ z (z + 1)) (right_mem_segment ℝ z (z + 1))
  have he : F (z + 1) - F z = -g z := by
    dsimp [F]
    rw [hper z]
    ring
  rw [he, norm_neg] at hm
  simpa [g] using hm

#print axioms boundary_periodic_strip_deriv_contraction

/-- A bounded periodic holomorphic strip function has a geometrically small
derivative on strips reduced by successive widths of four.
Source: Schmid, Invent. Math. 22 (1973), (8.17), periodic strip decay. -/
theorem boundary_periodic_strip_deriv_iterate (f : ℂ → ℂ) (h M : ℝ) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f {w : ℂ | |w.im| < h}) (hper : Function.Periodic f 1)
    (hb : ∀ w : ℂ, |w.im| < h → ‖f w‖ ≤ M)
    (N : ℕ) (z : ℂ) (hz : |z.im| < h - 1 - 4 * (N : ℝ)) :
    ‖deriv f z‖ ≤ 2 * M / (2 : ℝ) ^ N := by
  induction N generalizing z with
  | zero =>
    simpa only [pow_zero, div_one] using
      boundary_strip_deriv_bound f h 1 M (by norm_num) hf hb z (by simpa using hz)
  | succ N ih =>
    let H := h - 1 - 4 * (N : ℝ)
    have hfH : DifferentiableOn ℂ f {w : ℂ | |w.im| < H} := hf.mono (by
      intro w hw
      change |w.im| < h
      dsimp [H] at hw
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith)
    have hB : ∀ w : ℂ, |w.im| < H → ‖deriv f w‖ ≤ 2 * M / (2 : ℝ) ^ N :=
      fun w hw ↦ ih w hw
    have hzH : |z.im| < H - 4 := by
      dsimp [H]
      simp only [Nat.cast_add, Nat.cast_one] at hz
      linarith
    have hc := boundary_periodic_strip_deriv_contraction f H (2 * M / (2 : ℝ) ^ N)
      (by positivity) hfH hper hB z hzH
    calc
      _ ≤ (2 * M / (2 : ℝ) ^ N) / 2 := hc
      _ = _ := by rw [div_div, pow_succ]

#print axioms boundary_periodic_strip_deriv_iterate

/-- A bounded periodic holomorphic function on a horizontal strip has an
exponentially small derivative at its centre. This positive rate suffices
for the strip argument without using the sharp hyperbolic-sine constant.
Source: Schmid, Invent. Math. 22 (1973), (8.17). -/
theorem boundary_periodic_strip_deriv_decay (f : ℂ → ℂ) (h M : ℝ) (hh : 2 ≤ h) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f {w : ℂ | |w.im| < h}) (hper : Function.Periodic f 1)
    (hb : ∀ w : ℂ, |w.im| < h → ‖f w‖ ≤ M) :
    ‖deriv f 0‖ ≤ 8 * M * Real.exp (-(Real.log 2 / 4) * h) := by
  let N := Nat.floor ((h - 2) / 4)
  have hN : (N : ℝ) ≤ (h - 2) / 4 := Nat.floor_le (by linarith)
  have hNlt : (h - 2) / 4 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hz : |(0 : ℂ).im| < h - 1 - 4 * (N : ℝ) := by simp only [Complex.zero_im, abs_zero]; linarith
  have hd := boundary_periodic_strip_deriv_iterate f h M hM hf hper hb N 0 hz
  have hheight : h ≤ 4 * ((N : ℝ) + 2) := by linarith
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have harg : -(((N + 2 : ℕ) : ℝ) * Real.log 2) ≤ -(Real.log 2 / 4) * h := by
    simp only [Nat.cast_add, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right hheight hlog.le]
  have he : Real.exp (-(((N + 2 : ℕ) : ℝ) * Real.log 2)) = ((2 : ℝ) ^ (N + 2))⁻¹ := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hdec : ((2 : ℝ) ^ (N + 2))⁻¹ ≤ Real.exp (-(Real.log 2 / 4) * h) := by
    rw [← he]
    exact Real.exp_le_exp.mpr harg
  calc
    _ ≤ 2 * M / (2 : ℝ) ^ N := hd
    _ = 8 * M * ((2 : ℝ) ^ (N + 2))⁻¹ := by
      have hn0 : (2 : ℝ) ^ N ≠ 0 := ne_of_gt (by positivity)
      rw [pow_add]
      norm_num <;> field_simp [hn0] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdec (by positivity)

#print axioms boundary_periodic_strip_deriv_decay
end HodgeLean.Foundations.Program
