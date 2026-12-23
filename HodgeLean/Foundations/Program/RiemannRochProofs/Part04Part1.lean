module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part03

@[expose] public section
set_option maxHeartbeats 400000
noncomputable section
open Manifold Set Filter Topology
open TauCeti.Contour
open MeasureTheory
open scoped ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

/-- RiemannRochTop: paths in the same exterior supporting half-plane are homotopic off the punctures. -/
lemma RiemannRochTop_supporting_halfplane_paths (A : Set ℂ) (f : ℂ →ₗ[ℝ] ℝ)
    (R L : ℝ) (hRL : R < L) (hA : ∀ z ∈ A, f z ≤ R)
    {x y : {z : ℂ // z ∉ A}} (γ δ : Path x y)
    (hγ : ∀ t, L ≤ f (γ t)) (hδ : ∀ t, L ≤ f (δ t)) : γ.Homotopic δ := by
  apply RiemannRochTop_convex_paths_homotopic A {z | L ≤ f z} _ _ γ δ hγ hδ
  · intro u hu v hv a b ha hb hab
    change L ≤ f (a • u + b • v)
    simp only [map_add, map_smul, smul_eq_mul]
    calc
      L = (a + b) * L := by rw [hab, one_mul]
      _ ≤ a * f u + b * f v := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hu), mul_nonneg hb (sub_nonneg.mpr hv)]
  · intro z hz hm
    exact (not_le_of_gt hRL) (hz.trans (hA z hm))

/-- RiemannRochTop: exterior supporting half-planes allow straight representatives of paths. -/
lemma RiemannRochTop_supporting_halfplane_straight (A : Set ℂ) (f : ℂ →ₗ[ℝ] ℝ)
    (R L : ℝ) (hRL : R < L) (hA : ∀ z ∈ A, f z ≤ R)
    {x y : {z : ℂ // z ∉ A}} (γ : Path x y) (hγ : ∀ t, L ≤ f (γ t)) :
    ∃ δ : Path x y, γ.Homotopic δ ∧
      (∀ t, (δ t : ℂ) = AffineMap.lineMap (x : ℂ) y (t : ℝ)) := by
  have hx : L ≤ f x := by simpa using hγ 0
  have hy : L ≤ f y := by simpa using hγ 1
  have hl : ∀ t : unitInterval, L ≤ f (AffineMap.lineMap (x : ℂ) y (t : ℝ)) := by
    intro t
    rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hx),
      mul_nonneg t.property.1 (sub_nonneg.mpr hy)]
  let δ : Path x y := {
    toFun := fun t ↦ ⟨AffineMap.lineMap (x : ℂ) y (t : ℝ),
      fun hm ↦ (not_le_of_gt hRL) ((hl t).trans (hA _ hm))⟩
    continuous_toFun := by fun_prop
    source' := by apply Subtype.ext; simp
    target' := by apply Subtype.ext; simp }
  exact ⟨δ, RiemannRochTop_supporting_halfplane_paths A f R L hRL hA γ δ hγ hl,
    fun _ ↦ rfl⟩

/-- RiemannRochTop: exterior quadrant paths straighten without meeting a bounded puncture set. -/
lemma RiemannRochTop_quadrant_path_straight (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    {x y : {z : ℂ // z ∉ A}} (γ : Path x y)
    (hγ : ∀ t, L ≤ ‖(γ t : ℂ)‖)
    (hre : ∀ t, 0 ≤ (γ t : ℂ).re) (him : ∀ t, 0 ≤ (γ t : ℂ).im) :
    ∃ δ : Path x y, γ.Homotopic δ ∧
      (∀ t, (δ t : ℂ) = AffineMap.lineMap (x : ℂ) y (t : ℝ)) := by
  refine RiemannRochTop_supporting_halfplane_straight A
    (Complex.reLm + Complex.imLm) (2 * R) L hRL ?_ γ ?_
  · intro z hz
    change z.re + z.im ≤ 2 * R
    have hr := (le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans (hA z hz))
    have hi := (le_abs_self z.im).trans ((Complex.abs_im_le_norm z).trans (hA z hz))
    linarith
  · intro t
    change L ≤ (γ t : ℂ).re + (γ t : ℂ).im
    have hn := Complex.norm_le_abs_re_add_abs_im (γ t : ℂ)
    rw [abs_of_nonneg (hre t), abs_of_nonneg (him t)] at hn
    exact (hγ t).trans hn

/-- RiemannRochTop: circular arcs within the first quadrant have straight representatives off bounded punctures. -/
lemma RiemannRochTop_quarter_arc_straight (A : Set ℂ) (R L : ℝ)
    (hL : 0 ≤ L) (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    {x y : {z : ℂ // z ∉ A}} (γ : Path x y) (θ : unitInterval → ℝ)
    (hθ : ∀ t, 0 ≤ θ t ∧ θ t ≤ Real.pi / 2)
    (hγ : ∀ t, (γ t : ℂ) = Complex.exp ((θ t : ℂ) * Complex.I) * (L : ℂ)) :
    ∃ δ : Path x y, γ.Homotopic δ ∧
      (∀ t, (δ t : ℂ) = AffineMap.lineMap (x : ℂ) y (t : ℝ)) := by
  refine RiemannRochTop_quadrant_path_straight A R L hRL hA γ ?_ ?_ ?_
  · intro t
    rw [hγ t]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hL, le_refl]
  · intro t
    rw [hγ t]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.exp_ofReal_mul_I_re]
    exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθ t).1, Real.pi_pos],
      (hθ t).2⟩) hL
  · intro t
    rw [hγ t]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_add, Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hθ t).1
      (by linarith [(hθ t).2, Real.pi_pos])) hL

/-- RiemannRochTop: rotating the supporting quadrant preserves exterior path straightening. -/
lemma RiemannRochTop_rotated_quadrant_path_straight (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R) (c : ℂ) (hc : ‖c‖ = 1)
    {x y : {z : ℂ // z ∉ A}} (γ : Path x y)
    (hγ : ∀ t, L ≤ ‖(γ t : ℂ)‖)
    (hre : ∀ t, 0 ≤ (c * (γ t : ℂ)).re)
    (him : ∀ t, 0 ≤ (c * (γ t : ℂ)).im) :
    ∃ δ : Path x y, γ.Homotopic δ ∧
      (∀ t, (δ t : ℂ) = AffineMap.lineMap (x : ℂ) y (t : ℝ)) := by
  have hn : ∀ z : ℂ, ‖c * z‖ = ‖z‖ := by intro z; rw [norm_mul, hc, one_mul]
  refine RiemannRochTop_supporting_halfplane_straight A
    ((Complex.reLm + Complex.imLm).comp (LinearMap.mulLeft ℝ c))
    (2 * R) L hRL ?_ γ ?_
  · intro z hz
    change (c * z).re + (c * z).im ≤ 2 * R
    have hz' : ‖c * z‖ ≤ R := by rw [hn]; exact hA z hz
    have hr := (le_abs_self (c * z).re).trans ((Complex.abs_re_le_norm _).trans hz')
    have hi := (le_abs_self (c * z).im).trans ((Complex.abs_im_le_norm _).trans hz')
    linarith
  · intro t
    change L ≤ (c * (γ t : ℂ)).re + (c * (γ t : ℂ)).im
    have hb := Complex.norm_le_abs_re_add_abs_im (c * (γ t : ℂ))
    rw [abs_of_nonneg (hre t), abs_of_nonneg (him t), hn] at hb
    exact (hγ t).trans hb

/-- RiemannRochTop: circular arcs of angular width at most a quarter turn straighten off bounded punctures. -/
lemma RiemannRochTop_rotated_quarter_arc_straight (A : Set ℂ) (R L a : ℝ)
    (hL : 0 ≤ L) (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    {x y : {z : ℂ // z ∉ A}} (γ : Path x y) (θ : unitInterval → ℝ)
    (hθ : ∀ t, a ≤ θ t ∧ θ t ≤ a + Real.pi / 2)
    (hγ : ∀ t, (γ t : ℂ) = Complex.exp ((θ t : ℂ) * Complex.I) * (L : ℂ)) :
    ∃ δ : Path x y, γ.Homotopic δ ∧
      (∀ t, (δ t : ℂ) = AffineMap.lineMap (x : ℂ) y (t : ℝ)) := by
  let c := Complex.exp ((-a : ℝ) * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he : ∀ t, c * (γ t : ℂ) =
      Complex.exp (((θ t - a : ℝ) : ℂ) * Complex.I) * (L : ℂ) := by
    intro t
    rw [hγ t, ← mul_assoc]
    dsimp [c]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  refine RiemannRochTop_rotated_quadrant_path_straight A R L hRL hA c hc γ ?_ ?_ ?_
  · intro t
    rw [hγ t]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hL, le_refl]
  · intro t
    rw [he t]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.exp_ofReal_mul_I_re]
    exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθ t).1, Real.pi_pos],
      by linarith [(hθ t).2]⟩) hL
  · intro t
    rw [he t]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_add, Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(hθ t).1])
      (by linarith [(hθ t).2, Real.pi_pos])) hL

/-- RiemannRochTop: subpaths spanning at most a quarter of an outer circle straighten off bounded punctures. -/
lemma RiemannRochTop_outer_circle_subpath_straight (A : Set ℂ) (R L : ℝ)
    (hL : 0 ≤ L) (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    {x : {z : ℂ // z ∉ A}} (γ : Path x x)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) =
      Complex.exp (((t : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) * (L : ℂ))
    (a b : unitInterval) (hab : a ≤ b) (hwidth : (b : ℝ) - (a : ℝ) ≤ 1 / 4) :
    ∃ δ : Path (γ a) (γ b), (γ.subpath a b).Homotopic δ ∧
      (∀ t, (δ t : ℂ) = AffineMap.lineMap (γ a : ℂ) (γ b : ℂ) (t : ℝ)) := by
  refine RiemannRochTop_rotated_quarter_arc_straight A R L ((a : ℝ) * (2 * Real.pi))
    hL hRL hA (γ.subpath a b)
    (fun t ↦ (Icc.convexComb a b t : ℝ) * (2 * Real.pi)) ?_ ?_
  · intro t
    have hv : Icc.convexComb a b t ∈ Set.Icc a b := by
      rw [← Set.uIcc_of_le hab, ← Path.range_subpathAux a b]
      exact ⟨t, rfl⟩
    have hva : (a : ℝ) ≤ (Icc.convexComb a b t : ℝ) := hv.1
    have hvb : (Icc.convexComb a b t : ℝ) ≤ (b : ℝ) := hv.2
    refine ⟨mul_le_mul_of_nonneg_right hva (by positivity), ?_⟩
    have hb := mul_le_mul_of_nonneg_right hvb (show 0 ≤ 2 * Real.pi by positivity)
    have hw := mul_le_mul_of_nonneg_right hwidth (show 0 ≤ 2 * Real.pi by positivity)
    nlinarith
  · intro t
    exact hγ (Icc.convexComb a b t)

/-- RiemannRochTop: positive outer circles have four-edge representatives at their quarter-turn vertices. -/
lemma RiemannRochTop_outer_circle_four_edges (A : Set ℂ) (R L : ℝ)
    (hL : 0 ≤ L) (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    {x : {z : ℂ // z ∉ A}} (γ : Path x x)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) =
      Complex.exp (((t : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) * (L : ℂ)) :
    ∃ t : Fin 5 → unitInterval, (∀ k, (t k : ℝ) = (k.val : ℝ) / 4) ∧
      t 0 = 0 ∧ t (Fin.last 4) = 1 ∧
      ∃ δ : (k : Fin 4) → Path (γ (t k.castSucc)) (γ (t k.succ)),
        (∀ k u, (δ k u : ℂ) = AffineMap.lineMap (γ (t k.castSucc) : ℂ)
          (γ (t k.succ) : ℂ) (u : ℝ)) ∧
        (Path.concat (γ ∘ t) δ).Homotopic (γ.subpath (t 0) (t (Fin.last 4))) := by
  let t : Fin 5 → unitInterval := fun k ↦ ⟨(k.val : ℝ) / 4, by
    constructor
    · positivity
    · have hk : k.val ≤ 4 := by omega
      have hk' : (k.val : ℝ) ≤ 4 := by exact_mod_cast hk
      linarith⟩
  have ht0 : t 0 = 0 := by apply Subtype.ext; norm_num [t]
  have ht1 : t (Fin.last 4) = 1 := by apply Subtype.ext; norm_num [t]
  have hs : ∀ k : Fin 4, ∃ δ : Path (γ (t k.castSucc)) (γ (t k.succ)),
      (γ.subpath (t k.castSucc) (t k.succ)).Homotopic δ ∧
      (∀ u, (δ u : ℂ) = AffineMap.lineMap (γ (t k.castSucc) : ℂ)
        (γ (t k.succ) : ℂ) (u : ℝ)) := by
    intro k
    apply RiemannRochTop_outer_circle_subpath_straight A R L hL hRL hA γ hγ
    · change (k.val : ℝ) / 4 ≤ ((k.val + 1 : ℕ) : ℝ) / 4
      push_cast
      linarith
    · change ((k.val + 1 : ℕ) : ℝ) / 4 - (k.val : ℝ) / 4 ≤ 1 / 4
      push_cast
      linarith
  choose δ hhom hδ using hs
  refine ⟨t, fun _ ↦ rfl, ht0, ht1, δ, hδ, ?_⟩
  exact (Path.Homotopic.concat_hcomp _ _ _ (fun k ↦ (hhom k).symm)).trans
    (Path.Homotopic.concat_subpath γ t)

/-- RiemannRochTop: straight edges on one side of the imaginary axis preserve the diamond height. -/
lemma RiemannRochTop_diamond_line_height (x y : ℂ) (L σ : ℝ)
    (hx : |x.re| + σ * x.im = L) (hy : |y.re| + σ * y.im = L)
    (hs : (0 ≤ x.re ∧ 0 ≤ y.re) ∨ (x.re ≤ 0 ∧ y.re ≤ 0))
    (t : unitInterval) :
    |(AffineMap.lineMap x y (t : ℝ)).re| +
      σ * (AffineMap.lineMap x y (t : ℝ)).im = L := by
  have ht : 0 ≤ (t : ℝ) := t.property.1
  have ht' : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have hr : (AffineMap.lineMap x y (t : ℝ)).re =
      (1 - (t : ℝ)) * x.re + (t : ℝ) * y.re := by
    simp [AffineMap.lineMap_apply, smul_eq_mul, Complex.mul_re]
    <;> ring
  have hi : (AffineMap.lineMap x y (t : ℝ)).im =
      (1 - (t : ℝ)) * x.im + (t : ℝ) * y.im := by
    simp [AffineMap.lineMap_apply, smul_eq_mul, Complex.mul_im]
    <;> ring
  rw [hr, hi]
  rcases hs with ⟨hxr, hyr⟩ | ⟨hxr, hyr⟩
  · rw [abs_of_nonneg hxr] at hx
    rw [abs_of_nonneg hyr] at hy
    rw [abs_of_nonneg (add_nonneg (mul_nonneg ht' hxr) (mul_nonneg ht hyr))]
    linear_combination (1 - (t : ℝ)) * hx + (t : ℝ) * hy
  · rw [abs_of_nonpos hxr] at hx
    rw [abs_of_nonpos hyr] at hy
    rw [abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht' hxr)
      (mul_nonpos_of_nonneg_of_nonpos ht hyr))]
    linear_combination (1 - (t : ℝ)) * hx + (t : ℝ) * hy

/-- RiemannRochTop: quarter turns of the unit circle are the four diamond vertices. -/
lemma RiemannRochTop_quarter_turn_vertices (k : Fin 5) :
    Complex.exp ((((k.val : ℝ) / 4 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      ![(1 : ℂ), Complex.I, -1, -Complex.I, 1] k := by
  fin_cases k
  · simp
  · convert Complex.exp_pi_div_two_mul_I using 1 <;> push_cast <;> ring
  · convert Complex.exp_pi_mul_I using 1 <;> push_cast <;> ring
  · have he : (((3 : ℝ) / 4 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) / 2 * Complex.I + (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    change Complex.exp ((((3 : ℝ) / 4 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = -Complex.I
    rw [he, Complex.exp_add_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  · convert Complex.exp_two_pi_mul_I using 1 <;> push_cast <;> ring

/-- RiemannRochTop: the four-edge outer-circle representative follows the upper and lower diamond boundaries. -/
lemma RiemannRochTop_outer_circle_diamond_edges (A : Set ℂ) (R L : ℝ)
    (hL : 0 ≤ L) (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    {x : {z : ℂ // z ∉ A}} (γ : Path x x)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) =
      Complex.exp (((t : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) * (L : ℂ)) :
    ∃ t : Fin 5 → unitInterval, (∀ k, (t k : ℝ) = (k.val : ℝ) / 4) ∧
      t 0 = 0 ∧ t (Fin.last 4) = 1 ∧
      ∃ δ : (k : Fin 4) → Path (γ (t k.castSucc)) (γ (t k.succ)),
        (∀ k u, |(δ k u : ℂ).re| +
          (if k.val < 2 then (1 : ℝ) else -1) * (δ k u : ℂ).im = L) ∧
        (Path.concat (γ ∘ t) δ).Homotopic (γ.subpath (t 0) (t (Fin.last 4))) := by
  obtain ⟨t, ht, ht0, ht1, δ, hδ, hhom⟩ :=
    RiemannRochTop_outer_circle_four_edges A R L hL hRL hA γ hγ
  have hv (k : Fin 5) : (γ (t k) : ℂ) =
      ![(L : ℂ), (L : ℂ) * Complex.I, -L, -(L : ℂ) * Complex.I, L] k := by
    rw [hγ, ht, RiemannRochTop_quarter_turn_vertices]
    fin_cases k <;> simp [mul_comm]
  refine ⟨t, ht, ht0, ht1, δ, ?_, hhom⟩
  intro k u
  rw [hδ]
  apply RiemannRochTop_diamond_line_height
  · fin_cases k <;> simp [hv, abs_of_nonneg hL]
  · fin_cases k <;> simp [hv, abs_of_nonneg hL]
  · fin_cases k <;> simp [hv, hL]

/-- RiemannRochTop: an outer circle has an upper diamond path and a lower diamond return path. -/
lemma RiemannRochTop_outer_circle_diamond_halves (A : Set ℂ) (R L : ℝ)
    (hL : 0 ≤ L) (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    {x : {z : ℂ // z ∉ A}} (γ : Path x x)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) =
      Complex.exp (((t : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) * (L : ℂ)) :
    ∃ y : {z : ℂ // z ∉ A}, ∃ u : Path x y, ∃ l : Path y x,
      (y : ℂ) = -(L : ℂ) ∧
      (∀ s, |(u s : ℂ).re| + (u s : ℂ).im = L) ∧
      (∀ s, |(l s : ℂ).re| - (l s : ℂ).im = L) ∧
      (u.trans l).Homotopic γ := by
  obtain ⟨t, ht, ht0, ht1, δ, hδ, hhom⟩ :=
    RiemannRochTop_outer_circle_diamond_edges A R L hL hRL hA γ hγ
  have hs : x = γ (t 0) := by rw [ht0, γ.source]
  have he : x = γ (t (Fin.last 4)) := by rw [ht1, γ.target]
  let u := ((δ 0).trans (δ 1)).cast hs rfl
  let l := ((δ 2).trans (δ 3)).cast rfl he
  refine ⟨γ (t 2), u, l, ?_, ?_, ?_, ?_⟩
  · rw [hγ, ht, RiemannRochTop_quarter_turn_vertices]
    simp
  · intro s
    have hr : u s ∈ Set.range ((δ 0).trans (δ 1)) := ⟨s, rfl⟩
    rw [Path.trans_range] at hr
    rcases hr with ⟨v, hv⟩ | ⟨v, hv⟩
    · simpa only [hv, Fin.val_zero, Nat.reduceLT, ↓reduceIte, one_mul] using hδ 0 v
    · simpa only [hv, Fin.val_one, Nat.reduceLT, ↓reduceIte, one_mul] using hδ 1 v
  · intro s
    have hr : l s ∈ Set.range ((δ 2).trans (δ 3)) := ⟨s, rfl⟩
    rw [Path.trans_range] at hr
    rcases hr with ⟨v, hv⟩ | ⟨v, hv⟩
    · simpa [hv, sub_eq_add_neg] using hδ 2 v
    · simpa [hv, sub_eq_add_neg] using hδ 3 v
  · have hg : (Path.concat (γ ∘ t) δ).Homotopic
        (((δ 0).trans (δ 1)).trans ((δ 2).trans (δ 3))) := by
      simp only [Path.concat_succ, Path.concat_zero]
      exact ((((Path.Homotopic.refl_trans (δ 0)).hcomp (Path.Homotopic.refl (δ 1))).hcomp
        (Path.Homotopic.refl (δ 2))).hcomp (Path.Homotopic.refl (δ 3))).trans
          (Path.Homotopic.trans_assoc ((δ 0).trans (δ 1)) (δ 2) (δ 3))
    have h := (hg.symm.trans hhom).pathCast hs he
    have hp : (γ.subpath (t 0) (t (Fin.last 4))).cast hs he = γ := by
      apply Path.ext
      funext s
      change (γ.subpath (t 0) (t (Fin.last 4))) s = γ s
      rw [ht0, ht1, Path.subpath_zero_one]
      rfl
    rw [hp] at h
    exact h

/-- RiemannRochTop: the lower diamond boundary lies below every puncture on its vertical line. -/
lemma RiemannRochTop_lower_diamond_slit (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    (z : ℂ) (hz : |z.re| - z.im = L) :
    ∀ b ∈ A, z.re = b.re → z.im < b.im := by
  intro b hb he
  have hr : |z.re| ≤ R := by rw [he]; exact (Complex.abs_re_le_norm b).trans (hA b hb)
  have hi := (neg_le_abs b.im).trans ((Complex.abs_im_le_norm b).trans (hA b hb))
  linarith

/-- RiemannRochTop: the central part of an upper diamond boundary lies above all bounded punctures. -/
lemma RiemannRochTop_upper_diamond_above (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    (z : ℂ) (hz : |z.re| + z.im = L) (hr : |z.re| ≤ R) :
    ∀ b ∈ A, b.im < z.im := by
  intro b hb
  have hi := (le_abs_self b.im).trans ((Complex.abs_im_le_norm b).trans (hA b hb))
  linarith

/-- RiemannRochTop: the central upper diamond graph joins points above every puncture. -/
lemma RiemannRochTop_upper_diamond_path (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    (x y : {z : ℂ // z ∉ A})
    (hx : |(x : ℂ).re| ≤ R) (hy : |(y : ℂ).re| ≤ R)
    (hxg : |(x : ℂ).re| + (x : ℂ).im = L)
    (hyg : |(y : ℂ).re| + (y : ℂ).im = L) :
    ∃ d : Path x y,
      (∀ t, (d t : ℂ).re = (1 - (t : ℝ)) * (x : ℂ).re + (t : ℝ) * (y : ℂ).re) ∧
      (∀ t, |(d t : ℂ).re| + (d t : ℂ).im = L) ∧
      (∀ t, |(d t : ℂ).re| ≤ R) ∧
      (∀ t b, b ∈ A → b.im < (d t : ℂ).im) := by
  let u : unitInterval → ℝ := fun t ↦ (1 - (t : ℝ)) * (x : ℂ).re + (t : ℝ) * (y : ℂ).re
  have hu : ∀ t, |u t| ≤ R := by
    intro t
    have hmem := (convex_Icc (-R) R) (abs_le.mp hx) (abs_le.mp hy)
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
    exact abs_le.mpr hmem
  let z : unitInterval → ℂ := fun t ↦ ⟨u t, L - |u t|⟩
  have hzg : ∀ t, |(z t).re| + (z t).im = L := by intro t; dsimp [z]; ring
  have habove : ∀ t b, b ∈ A → b.im < (z t).im := fun t ↦
    RiemannRochTop_upper_diamond_above A R L hRL hA (z t) (hzg t) (hu t)
  have hzc : Continuous z := by
    have he : z = fun t ↦ (u t : ℂ) + ((L - |u t| : ℝ) : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp [z]
    rw [he]
    dsimp [u]
    fun_prop
  let d : Path x y := {
    toFun := fun t ↦ ⟨z t, fun hm ↦ (lt_irrefl _) (habove t (z t) hm)⟩
    continuous_toFun := hzc.subtype_mk _
    source' := by
      apply Subtype.ext
      apply Complex.ext
      · simp [z, u]
      · simp only [z, u, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
        linarith
    target' := by
      apply Subtype.ext
      apply Complex.ext
      · simp [z, u]
      · simp only [z, u, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
        linarith }
  exact ⟨d, fun _ ↦ rfl, hzg, hu, habove⟩

/-- RiemannRochTop: upper diamond paths between points in one cut strip remain in that strip. -/
lemma RiemannRochTop_upper_diamond_strip_path (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R) (a : A) (ε : ℝ)
    (x y : {z : ℂ // z ∉ A})
    (hx : |(x : ℂ).re| ≤ R) (hy : |(y : ℂ).re| ≤ R)
    (hxg : |(x : ℂ).re| + (x : ℂ).im = L)
    (hyg : |(y : ℂ).re| + (y : ℂ).im = L)
    (hxs : |(x : ℂ).re - (a : ℂ).re| < ε)
    (hys : |(y : ℂ).re - (a : ℂ).re| < ε) :
    ∃ d : Path x y,
      (∀ t, (d t : ℂ).re = (1 - (t : ℝ)) * (x : ℂ).re + (t : ℝ) * (y : ℂ).re) ∧
      (∀ t, |(d t : ℂ).re| + (d t : ℂ).im = L) ∧
      (∀ t, |(d t : ℂ).re - (a : ℂ).re| < ε ∧ (a : ℂ).im < (d t : ℂ).im) := by
  obtain ⟨d, hd, hg, _, ha⟩ := RiemannRochTop_upper_diamond_path A R L hRL hA x y hx hy hxg hyg
  refine ⟨d, hd, hg, fun t ↦ ⟨?_, ha t a a.property⟩⟩
  have hxi : (x : ℂ).re ∈ Set.Ioo ((a : ℂ).re - ε) ((a : ℂ).re + ε) := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hxs
    constructor <;> linarith
  have hyi : (y : ℂ).re ∈ Set.Ioo ((a : ℂ).re - ε) ((a : ℂ).re + ε) := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hys
    constructor <;> linarith
  have hm := (convex_Ioo ((a : ℂ).re - ε) ((a : ℂ).re + ε)) hxi hyi
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
  simp only [Set.mem_Ioo, smul_eq_mul] at hm
  rw [hd t, abs_lt]
  constructor <;> linarith [hm.1, hm.2]

/-- RiemannRochTop: paths reconstructed from real coordinates are homotopic through those coordinates. -/
lemma RiemannRochTop_real_coordinate_paths_homotopic
    {X : Type} [TopologicalSpace X] (f : C(ℝ, X)) (g : C(X, ℝ))
    {x y : X} (γ δ : Path x y)
    (hγ : ∀ t, f (g (γ t)) = γ t) (hδ : ∀ t, f (g (δ t)) = δ t) :
    γ.Homotopic δ := by
  refine ⟨{
    toFun := fun p ↦ f ((1 - (p.1 : ℝ)) * g (γ p.2) + (p.1 : ℝ) * g (δ p.2))
    continuous_toFun := by fun_prop
    map_zero_left := by intro t; simpa using hγ t
    map_one_left := by intro t; simpa using hδ t
    prop' := ?_ }⟩
  intro t u hu
  have heq : δ u = γ u := by
    rcases hu with rfl | hu
    · simp
    · have : u = 1 := Set.mem_singleton_iff.mp hu
      subst u
      simp
  change f ((1 - (t : ℝ)) * g (γ u) + (t : ℝ) * g (δ u)) = γ u
  rw [heq]
  convert hγ u using 1 <;> congr 1 <;> ring

/-- RiemannRochTop: the entire upper diamond graph avoids a bounded puncture set. -/
lemma RiemannRochTop_upper_diamond_map (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R) :
    ∃ f : C(ℝ, {z : ℂ // z ∉ A}),
      ∀ s, (f s : ℂ) = (s : ℂ) + ((L - |s| : ℝ) : ℂ) * Complex.I := by
  let q : ℝ → ℂ := fun s ↦ (s : ℂ) + ((L - |s| : ℝ) : ℂ) * Complex.I
  have hq : ∀ s, q s ∉ A := by
    intro s hs
    have hr : |s| ≤ R := by
      have := (Complex.abs_re_le_norm (q s)).trans (hA _ hs)
      simpa [q] using this
    have hi : L - |s| ≤ R := by
      have := (le_abs_self (q s).im).trans ((Complex.abs_im_le_norm (q s)).trans (hA _ hs))
      simpa [q] using this
    linarith
  exact ⟨⟨fun s ↦ ⟨q s, hq s⟩, by dsimp [q]; fun_prop⟩, fun _ ↦ rfl⟩

/-- RiemannRochTop: upper diamond graph paths with the same endpoints are homotopic. -/
lemma RiemannRochTop_upper_diamond_paths_homotopic (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    {x y : {z : ℂ // z ∉ A}} (γ δ : Path x y)
    (hγ : ∀ t, |(γ t : ℂ).re| + (γ t : ℂ).im = L)
    (hδ : ∀ t, |(δ t : ℂ).re| + (δ t : ℂ).im = L) : γ.Homotopic δ := by
  obtain ⟨f, hf⟩ := RiemannRochTop_upper_diamond_map A R L hRL hA
  let g : C({z : ℂ // z ∉ A}, ℝ) := ⟨fun z ↦ (z : ℂ).re, by fun_prop⟩
  have he : ∀ z : {z : ℂ // z ∉ A}, |(z : ℂ).re| + (z : ℂ).im = L → f (g z) = z := by
    intro z hz
    apply Subtype.ext
    rw [hf]
    apply Complex.ext
    · simp [g]
    · simp only [g, ContinuousMap.coe_mk, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one,
        mul_zero, add_zero, zero_add]
      linarith
  exact RiemannRochTop_real_coordinate_paths_homotopic f g γ δ
    (fun t ↦ he _ (hγ t)) (fun t ↦ he _ (hδ t))

/-- RiemannRochTop: a finite path chain stays in any set containing its initial point and segments. -/
lemma RiemannRochTop_concat_range_subset {X : Type} [TopologicalSpace X]
    (S : Set X) {n : ℕ} (p : Fin (n + 1) → X)
    (d : (k : Fin n) → Path (p k.castSucc) (p k.succ))
    (hp : p 0 ∈ S) (hd : ∀ k t, d k t ∈ S) : ∀ t, Path.concat p d t ∈ S := by
  induction n with
  | zero => simpa using (fun _ : unitInterval ↦ hp)
  | succ n ih =>
    intro t
    rw [Path.concat_succ]
    have hm : ((Path.concat (p ∘ Fin.castSucc) (fun k ↦ d k.castSucc)).trans
        (d (Fin.last n))) t ∈
        Set.range ((Path.concat (p ∘ Fin.castSucc) (fun k ↦ d k.castSucc)).trans
          (d (Fin.last n))) := ⟨t, rfl⟩
    rw [Path.trans_range] at hm
    rcases hm with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact (congrArg (fun z ↦ z ∈ S) hu).mp
        (ih (p ∘ Fin.castSucc) (fun k ↦ d k.castSucc) hp (fun k ↦ hd k.castSucc) u)
    · exact (congrArg (fun z ↦ z ∈ S) hu).mp (hd (Fin.last n) u)

/-- RiemannRochTop: vertically separated finite punctures have a strictly horizontally ordered enumeration. -/
lemma RiemannRochTop_ordered_punctures (A : Set ℂ) (hA : A.Finite)
    (hi : Set.InjOn Complex.re A) :
    ∃ n : ℕ, ∃ e : Fin n ≃ A, StrictMono (fun k ↦ (e k : ℂ).re) := by
  letI := hA.fintype
  have hinj : Function.Injective (fun a : A ↦ (a : ℂ).re) := by
    intro x y h
    exact Subtype.ext (hi x.property y.property h)
  letI : LinearOrder A := LinearOrder.lift' (fun a : A ↦ (a : ℂ).re) hinj
  let e : Fin (Fintype.card A) ≃o A := Fintype.orderIsoFinOfCardEq A rfl
  exact ⟨Fintype.card A, e.toEquiv, fun _ _ h ↦ e.strictMono h⟩

/-- RiemannRochTop: distinct vertical puncture lines have a uniform positive separation. -/
lemma RiemannRochTop_uniform_horizontal_separation (A : Set ℂ) (hA : A.Finite)
    (hi : Set.InjOn Complex.re A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b : A, a ≠ b → 4 * ε ≤ |(a : ℂ).re - (b : ℂ).re| := by
  letI := hA.fintype
  let D : Set ℝ := (fun p : A × A ↦ |(p.1 : ℂ).re - (p.2 : ℂ).re|) '' {p | p.1 ≠ p.2}
  have hD : D.Finite := (Set.toFinite _).image _
  have hn : (0 : ℝ) ∉ D := by
    rintro ⟨⟨a, b⟩, hab, he⟩
    exact hab (Subtype.ext (hi a.property b.property (sub_eq_zero.mp (abs_eq_zero.mp he))))
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hD.isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨δ / 4, by positivity, ?_⟩
  intro a b hab
  have hd : δ ≤ |(a : ℂ).re - (b : ℂ).re| := by
    apply le_of_not_gt
    intro hlt
    have hm : |(a : ℂ).re - (b : ℂ).re| ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hlt
    exact hb hm ⟨(a, b), hab, rfl⟩
  linarith

/-- RiemannRochTop: gaps between consecutive ordered cut intervals contain no puncture lines. -/
lemma RiemannRochTop_ordered_horizontal_gap {n : ℕ} (s : Fin (n + 1) → ℝ)
    (hs : StrictMono s) (ε : ℝ) (hε : 0 < ε) (k : Fin n) (u : ℝ)
    (hu : s k.castSucc + ε ≤ u ∧ u ≤ s k.succ - ε) :
    ∀ j, u ≠ s j := by
  intro j he
  by_cases hj : j ≤ k.castSucc
  · have hm := hs.monotone hj
    linarith [hu.1]
  · have hj' : k.succ ≤ j := by
      have : ¬j.val ≤ k.val := hj
      change k.val + 1 ≤ j.val
      omega
    have hm := hs.monotone hj'
    linarith [hu.2]

/-- RiemannRochTop: points between consecutive ordered cut intervals belong to the slit domain. -/
lemma RiemannRochTop_ordered_gap_slit (A : Set ℂ) {n : ℕ} (e : Fin (n + 1) ≃ A)
    (he : StrictMono (fun k ↦ (e k : ℂ).re)) (ε : ℝ) (hε : 0 < ε)
    (k : Fin n) (z : ℂ)
    (hz : (e k.castSucc : ℂ).re + ε ≤ z.re ∧ z.re ≤ (e k.succ : ℂ).re - ε) :
    ∀ b ∈ A, z.re = b.re → z.im < b.im := by
  intro b hb hzb
  obtain ⟨j, hj⟩ := e.surjective ⟨b, hb⟩
  have hn := RiemannRochTop_ordered_horizontal_gap (fun k ↦ (e k : ℂ).re) he ε hε k z.re hz j
  exact False.elim (hn (by simpa only [hj] using hzb))

/-- RiemannRochTop: finitely many positive widths have a common strictly smaller positive width. -/
lemma RiemannRochTop_finite_positive_width {ι : Type} [Finite ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε < w i := by
  have hD : (Set.range w).Finite := Set.finite_range w
  have hn : (0 : ℝ) ∉ Set.range w := by
    rintro ⟨i, hi⟩
    exact (ne_of_gt (hw i)) hi
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hD.isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨δ / 2, by positivity, ?_⟩
  intro i
  have hd : δ ≤ w i := by
    apply le_of_not_gt
    intro hi
    have hm : w i ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos (hw i)] using hi
    exact hb hm ⟨i, rfl⟩
  linarith

/-- RiemannRochTop: ordered punctures have disjoint uniform cut intervals inside prescribed widths. -/
lemma RiemannRochTop_ordered_cut_intervals (A : Set ℂ) (hA : A.Finite)
    (hi : Set.InjOn Complex.re A) (w : A → ℝ) (hw : ∀ a, 0 < w a) :
    ∃ n : ℕ, ∃ e : Fin n ≃ A, ∃ ε : ℝ, 0 < ε ∧
      StrictMono (fun k ↦ (e k : ℂ).re) ∧
      (∀ a, ε < w a) ∧
      (∀ i j, i < j → (e i : ℂ).re + ε < (e j : ℂ).re - ε) ∧
      (∀ a b : A, a ≠ b → 4 * ε ≤ |(a : ℂ).re - (b : ℂ).re|) := by
  letI := hA.fintype
  obtain ⟨n, e, he⟩ := RiemannRochTop_ordered_punctures A hA hi
  obtain ⟨δ, hδ, hd⟩ := RiemannRochTop_finite_positive_width w hw
  obtain ⟨η, hη, hsep⟩ := RiemannRochTop_uniform_horizontal_separation A hA hi
  let ε := min δ η
  have hε : 0 < ε := lt_min hδ hη
  have hεsep : ∀ a b : A, a ≠ b → 4 * ε ≤ |(a : ℂ).re - (b : ℂ).re| := by
    intro a b hab
    have : ε ≤ η := min_le_right _ _
    linarith [hsep a b hab]
  refine ⟨n, e, ε, hε, he, fun a ↦ lt_of_le_of_lt (min_le_left _ _) (hd a), ?_, hεsep⟩
  intro i j hij
  have hne : e i ≠ e j := fun h ↦ (ne_of_lt hij) (e.injective h)
  have hs := hεsep (e i) (e j) hne
  rw [abs_of_neg (sub_neg.mpr (he hij))] at hs
  linarith

/-- RiemannRochTop: lines shifted by a small uniform width from a puncture line miss every puncture. -/
lemma RiemannRochTop_shifted_cut_line_slit (A : Set ℂ) (ε : ℝ) (hε : 0 < ε)
    (hsep : ∀ a b : A, a ≠ b → 4 * ε ≤ |(a : ℂ).re - (b : ℂ).re|)
    (a : A) (z : ℂ) (hz : |z.re - (a : ℂ).re| = ε) :
    ∀ b ∈ A, z.re = b.re → z.im < b.im := by
  intro b hb he
  by_cases hab : a = ⟨b, hb⟩
  · have hr : (a : ℂ).re = b.re := congrArg (fun c : A ↦ (c : ℂ).re) hab
    rw [he, hr, sub_self, abs_zero] at hz
    linarith
  · have hs := hsep a ⟨b, hb⟩ hab
    rw [he, abs_sub_comm] at hz
    change 4 * ε ≤ |(a : ℂ).re - b.re| at hs
    linarith

/-- RiemannRochTop: upper diamond arcs cross prescribed puncture strips between uniformly shifted endpoints. -/
lemma RiemannRochTop_upper_diamond_cut_arc (A : Set ℂ) (R L ε : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R) (hε : 0 < ε)
    (hsep : ∀ a b : A, a ≠ b → 4 * ε ≤ |(a : ℂ).re - (b : ℂ).re|)
    (a : A) (w : ℝ) (hw : ε < w) (hR : |(a : ℂ).re| + ε ≤ R) :
    ∃ p q : {z : ℂ // z ∉ A}, ∃ d : Path p q,
      (p : ℂ).re = (a : ℂ).re - ε ∧ (q : ℂ).re = (a : ℂ).re + ε ∧
      (∀ b ∈ A, (p : ℂ).re = b.re → (p : ℂ).im < b.im) ∧
      (∀ b ∈ A, (q : ℂ).re = b.re → (q : ℂ).im < b.im) ∧
      (∀ t, |(d t : ℂ).re| + (d t : ℂ).im = L) ∧
      (∀ t, |(d t : ℂ).re - (a : ℂ).re| < w ∧ (a : ℂ).im < (d t : ℂ).im) := by
  obtain ⟨f, hf⟩ := RiemannRochTop_upper_diamond_map A R L hRL hA
  let p := f ((a : ℂ).re - ε)
  let q := f ((a : ℂ).re + ε)
  have hp : (p : ℂ).re = (a : ℂ).re - ε := by dsimp [p]; rw [hf]; simp
  have hq : (q : ℂ).re = (a : ℂ).re + ε := by dsimp [q]; rw [hf]; simp
  have hpg : |(p : ℂ).re| + (p : ℂ).im = L := by dsimp [p]; rw [hf]; simp
  have hqg : |(q : ℂ).re| + (q : ℂ).im = L := by dsimp [q]; rw [hf]; simp
  have hpε : |(p : ℂ).re - (a : ℂ).re| = ε := by rw [hp]; simp [abs_of_pos hε]
  have hqε : |(q : ℂ).re - (a : ℂ).re| = ε := by rw [hq]; simp [abs_of_pos hε]
  have hpR : |(p : ℂ).re| ≤ R := by
    rw [hp]
    have ht := abs_sub_le (a : ℂ).re 0 ε
    simp only [sub_zero, zero_sub, abs_neg, abs_of_pos hε] at ht
    exact ht.trans hR
  have hqR : |(q : ℂ).re| ≤ R := by
    rw [hq]
    have ht := abs_add_le (a : ℂ).re ε
    rw [abs_of_pos hε] at ht
    exact ht.trans hR
  obtain ⟨d, _, hdg, hds⟩ := RiemannRochTop_upper_diamond_strip_path A R L hRL hA a w p q
    hpR hqR hpg hqg (hpε ▸ hw) (hqε ▸ hw)
  exact ⟨p, q, d, hp, hq, RiemannRochTop_shifted_cut_line_slit A ε hε hsep a p hpε,
    RiemannRochTop_shifted_cut_line_slit A ε hε hsep a q hqε, hdg, hds⟩

/-- RiemannRochTop: arbitrary points on the upper diamond graph are joined by its horizontally linear path. -/
lemma RiemannRochTop_upper_diamond_graph_path (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    (x y : {z : ℂ // z ∉ A})
    (hx : |(x : ℂ).re| + (x : ℂ).im = L)
    (hy : |(y : ℂ).re| + (y : ℂ).im = L) :
    ∃ d : Path x y,
      (∀ t, (d t : ℂ).re = (1 - (t : ℝ)) * (x : ℂ).re + (t : ℝ) * (y : ℂ).re) ∧
      (∀ t, |(d t : ℂ).re| + (d t : ℂ).im = L) := by
  obtain ⟨f, hf⟩ := RiemannRochTop_upper_diamond_map A R L hRL hA
  have he : ∀ z : {z : ℂ // z ∉ A}, |(z : ℂ).re| + (z : ℂ).im = L → f (z : ℂ).re = z := by
    intro z hz
    apply Subtype.ext
    rw [hf]
    apply Complex.ext
    · simp
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      linarith
  let d : Path x y := {
    toFun := fun t ↦ f ((1 - (t : ℝ)) * (x : ℂ).re + (t : ℝ) * (y : ℂ).re)
    continuous_toFun := by fun_prop
    source' := by simpa using he x hx
    target' := by simpa using he y hy }
  refine ⟨d, ?_, ?_⟩
  · intro t
    change (f _ : ℂ).re = _
    rw [hf]
    simp
  · intro t
    change |(f _ : ℂ).re| + (f _ : ℂ).im = L
    rw [hf]
    simp

/-- RiemannRochTop: successive ordered cut arcs are joined along the upper diamond through the slit domain. -/
lemma RiemannRochTop_upper_diamond_gap_path (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    {n : ℕ} (e : Fin (n + 1) ≃ A) (he : StrictMono (fun k ↦ (e k : ℂ).re))
    (ε : ℝ) (hε : 0 < ε) (k : Fin n)
    (hgap : (e k.castSucc : ℂ).re + ε ≤ (e k.succ : ℂ).re - ε)
    (x y : {z : ℂ // z ∉ A})
    (hxr : (x : ℂ).re = (e k.castSucc : ℂ).re + ε)
    (hyr : (y : ℂ).re = (e k.succ : ℂ).re - ε)
    (hxg : |(x : ℂ).re| + (x : ℂ).im = L)
    (hyg : |(y : ℂ).re| + (y : ℂ).im = L) :
    ∃ d : Path x y, (∀ t, |(d t : ℂ).re| + (d t : ℂ).im = L) ∧
      (∀ t b, b ∈ A → (d t : ℂ).re = b.re → (d t : ℂ).im < b.im) := by
  obtain ⟨d, hd, hg⟩ := RiemannRochTop_upper_diamond_graph_path A R L hRL hA x y hxg hyg
  have hxy : (x : ℂ).re ≤ (y : ℂ).re := by rw [hxr, hyr]; exact hgap
  refine ⟨d, hg, fun t ↦ RiemannRochTop_ordered_gap_slit A e he ε hε k (d t) ?_⟩
  have hm := (convex_Icc (x : ℂ).re (y : ℂ).re)
    (show (x : ℂ).re ∈ Set.Icc (x : ℂ).re (y : ℂ).re from ⟨le_rfl, hxy⟩)
    (show (y : ℂ).re ∈ Set.Icc (x : ℂ).re (y : ℂ).re from ⟨hxy, le_rfl⟩)
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
  simp only [Set.mem_Icc, smul_eq_mul] at hm
  rw [← hd t] at hm
  simpa only [hxr, hyr] using hm

/-- RiemannRochTop: points beyond the extreme ordered puncture lines lie in the slit domain. -/
lemma RiemannRochTop_ordered_outer_lines_slit (A : Set ℂ) {n : ℕ}
    (e : Fin (n + 1) ≃ A) (he : StrictMono (fun k ↦ (e k : ℂ).re)) (z : ℂ)
    (hz : z.re < (e 0 : ℂ).re ∨ (e (Fin.last n) : ℂ).re < z.re) :
    ∀ b ∈ A, z.re = b.re → z.im < b.im := by
  intro b hb hzb
  obtain ⟨j, hj⟩ := e.surjective ⟨b, hb⟩
  have hjb : (e j : ℂ).re = b.re := congrArg (fun a : A ↦ (a : ℂ).re) hj
  rcases hz with hl | hr
  · have hm := he.monotone (show (0 : Fin (n + 1)) ≤ j from Nat.zero_le _)
    rw [hjb] at hm
    exact False.elim (by linarith)
  · have hm := he.monotone (Fin.le_last j)
    rw [hjb] at hm
    exact False.elim (by linarith)

/-- RiemannRochTop: upper diamond end segments beyond the puncture lines stay in the slit domain. -/
lemma RiemannRochTop_upper_diamond_tail_path (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    {n : ℕ} (e : Fin (n + 1) ≃ A) (he : StrictMono (fun k ↦ (e k : ℂ).re))
    (x y : {z : ℂ // z ∉ A})
    (hxg : |(x : ℂ).re| + (x : ℂ).im = L)
    (hyg : |(y : ℂ).re| + (y : ℂ).im = L)
    (hside : ((x : ℂ).re < (e 0 : ℂ).re ∧ (y : ℂ).re < (e 0 : ℂ).re) ∨
      ((e (Fin.last n) : ℂ).re < (x : ℂ).re ∧ (e (Fin.last n) : ℂ).re < (y : ℂ).re)) :
    ∃ d : Path x y, (∀ t, |(d t : ℂ).re| + (d t : ℂ).im = L) ∧
      (∀ t b, b ∈ A → (d t : ℂ).re = b.re → (d t : ℂ).im < b.im) := by
  obtain ⟨d, hd, hg⟩ := RiemannRochTop_upper_diamond_graph_path A R L hRL hA x y hxg hyg
  refine ⟨d, hg, fun t ↦ RiemannRochTop_ordered_outer_lines_slit A e he (d t) ?_⟩
  rw [hd t]
  rcases hside with hl | hr
  · left
    exact (convex_Iio (e 0 : ℂ).re) hl.1 hl.2
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
  · right
    exact (convex_Ioi (e (Fin.last n) : ℂ).re) hr.1 hr.2
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))

/-- RiemannRochTop: ordered upper diamond cuts have a compatible family of slit-domain connecting paths. -/
lemma RiemannRochTop_upper_diamond_ordered_gaps (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hbound : ∀ z ∈ A, ‖z‖ ≤ R)
    {n : ℕ} (e : Fin (n + 1) ≃ A) (he : StrictMono (fun k ↦ (e k : ℂ).re))
    (ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ k : Fin n, (e k.castSucc : ℂ).re + ε ≤ (e k.succ : ℂ).re - ε)
    (x : {z : ℂ // z ∉ A}) (hx : (x : ℂ).re < (e 0 : ℂ).re)
    (hxg : |(x : ℂ).re| + (x : ℂ).im = L)
    (p q : Fin (n + 1) → {z : ℂ // z ∉ A})
    (hp : ∀ k, (p k : ℂ).re = (e k : ℂ).re - ε)
    (hq : ∀ k, (q k : ℂ).re = (e k : ℂ).re + ε)
    (hpg : ∀ k, |(p k : ℂ).re| + (p k : ℂ).im = L)
    (hqg : ∀ k, |(q k : ℂ).re| + (q k : ℂ).im = L) :
    let v : Fin (n + 2) → {z : ℂ // z ∉ A} := Fin.cases x q
    ∃ g : (k : Fin (n + 1)) → Path (v k.castSucc) (p k),
      (∀ k t, |(g k t : ℂ).re| + (g k t : ℂ).im = L) ∧
      (∀ k t b, b ∈ A → (g k t : ℂ).re = b.re → (g k t : ℂ).im < b.im) := by
  dsimp only
  have hg : ∀ k : Fin (n + 1), ∃ g : Path (Fin.cases x q k.castSucc) (p k),
      (∀ t, |(g t : ℂ).re| + (g t : ℂ).im = L) ∧
      (∀ t b, b ∈ A → (g t : ℂ).re = b.re → (g t : ℂ).im < b.im) := by
    intro k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · exact RiemannRochTop_upper_diamond_tail_path A R L hRL hbound e he x (p 0)
        hxg (hpg 0) (Or.inl ⟨hx, by rw [hp 0]; linarith⟩)
    · exact RiemannRochTop_upper_diamond_gap_path A R L hRL hbound e he ε hε i
        (hgap i) (q i.castSucc) (p i.succ) (hq i.castSucc) (hp i.succ)
        (hqg i.castSucc) (hpg i.succ)
  choose g hg₁ hg₂ using hg
  exact ⟨g, hg₁, hg₂⟩

/-- RiemannRochTop: paths in one convex disk are homotopic while avoiding the punctures. -/
lemma RiemannRochTop_disk_paths_homotopic (A : Set ℂ) {x y : {z : ℂ // z ∉ A}}
    (γ δ : Path x y) (c : ℂ) (ε : ℝ) (hball : Metric.ball c ε ⊆ Aᶜ)
    (hγ : ∀ t, (γ t : ℂ) ∈ Metric.ball c ε)
    (hδ : ∀ t, (δ t : ℂ) ∈ Metric.ball c ε) : γ.Homotopic δ := by
  refine ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (γ p.2 : ℂ) + (p.1 : ℝ) • (δ p.2 : ℂ),
      hball ((convex_ball c ε) (hγ p.2) (hδ p.2)
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel 1 _))⟩
    continuous_toFun := by fun_prop
    map_zero_left := by intro t; apply Subtype.ext; simp
    map_one_left := by intro t; apply Subtype.ext; simp
    prop' := ?_ }⟩
  intro t u hu
  have heq : δ u = γ u := by
    rcases hu with rfl | hu
    · simp
    · have : u = 1 := Set.mem_singleton_iff.mp hu
      subst u
      simp
  apply Subtype.ext
  change (1 - (t : ℝ)) • (γ u : ℂ) + (t : ℝ) • (δ u : ℂ) = (γ u : ℂ)
  rw [heq, ← add_smul, sub_add_cancel, one_smul]

/-- RiemannRochTop: a path in a puncture-free disk has a straight representative. -/
lemma RiemannRochTop_disk_straight_path (A : Set ℂ) {x y : {z : ℂ // z ∉ A}}
    (γ : Path x y) (c : ℂ) (ε : ℝ) (hball : Metric.ball c ε ⊆ Aᶜ)
    (hγ : ∀ t, (γ t : ℂ) ∈ Metric.ball c ε) :
    ∃ δ : Path x y, (∀ t, (δ t : ℂ) = AffineMap.lineMap (x : ℂ) y (t : ℝ)) ∧
      δ.Homotopic γ := by
  have hx : (x : ℂ) ∈ Metric.ball c ε := by simpa using hγ 0
  have hy : (y : ℂ) ∈ Metric.ball c ε := by simpa using hγ 1
  have hseg : ∀ t : unitInterval,
      AffineMap.lineMap (x : ℂ) y (t : ℝ) ∈ Metric.ball c ε := by
    intro t
    rw [AffineMap.lineMap_apply_module]
    exact (convex_ball c ε) hx hy (sub_nonneg.mpr t.property.2) t.property.1
      (sub_add_cancel 1 _)
  let δ : Path x y := {
    toFun := fun t ↦ ⟨AffineMap.lineMap (x : ℂ) y (t : ℝ), hball (hseg t)⟩
    continuous_toFun := by fun_prop
    source' := by apply Subtype.ext; simp
    target' := by apply Subtype.ext; simp }
  exact ⟨δ, fun _ ↦ rfl, RiemannRochTop_disk_paths_homotopic A δ γ c ε hball hseg hγ⟩

/-- RiemannRochTop: finite puncture avoidance permits a polygonal representative of every path. -/
lemma RiemannRochTop_polygonal_subdivision (A : Set ℂ) (hA : A.Finite)
    {x y : {z : ℂ // z ∉ A}} (γ : Path x y) :
    ∃ N : ℕ, ∃ t : Fin (N + 1) → unitInterval, t 0 = 0 ∧ t (Fin.last N) = 1 ∧
      ∃ δ : (k : Fin N) → Path (γ (t k.castSucc)) (γ (t k.succ)),
        (∀ k u, (δ k u : ℂ) = AffineMap.lineMap (γ (t k.castSucc) : ℂ)
          (γ (t k.succ) : ℂ) (u : ℝ)) ∧
        (Path.concat (γ ∘ t) δ).Homotopic (γ.subpath (t 0) (t (Fin.last N))) := by
  let γ' : C(unitInterval, ℂ) := ⟨fun u ↦ (γ u : ℂ), by fun_prop⟩
  obtain ⟨t, ht, hmono, ⟨N, hN⟩, hcover⟩ :=
    RiemannRochTop_punctured_subdivision A hA γ' (fun u ↦ (γ u).property)
  have hpaths : ∀ k : Fin N, ∃ δ : Path (γ (t k.val)) (γ (t (k.val + 1))),
      (∀ u, (δ u : ℂ) = AffineMap.lineMap (γ (t k.val) : ℂ)
        (γ (t (k.val + 1)) : ℂ) (u : ℝ)) ∧
      δ.Homotopic (γ.subpath (t k.val) (t (k.val + 1))) := by
    intro k
    obtain ⟨c, ε, _, hball, hc⟩ := hcover k.val
    apply RiemannRochTop_disk_straight_path A _ c ε hball
    intro u
    have hmem : (γ.subpath (t k.val) (t (k.val + 1))) u ∈
        γ '' Set.Icc (t k.val) (t (k.val + 1)) := by
      have hrange : (γ.subpath (t k.val) (t (k.val + 1))) u ∈
          Set.range (γ.subpath (t k.val) (t (k.val + 1))) := ⟨u, rfl⟩
      rw [Path.range_subpath, Set.uIcc_of_le (hmono (Nat.le_succ _))] at hrange
      exact hrange
    obtain ⟨v, hv, heq⟩ := hmem
    rw [← heq]
    exact hc v hv
  choose δ hδ hhom using hpaths
  refine ⟨N, fun k ↦ t k.val, ht, hN N le_rfl, δ, hδ, ?_⟩
  exact (Path.Homotopic.concat_hcomp _ _ _ hhom).trans
    (Path.Homotopic.concat_subpath γ (fun k : Fin (N + 1) ↦ t k.val))

/-- RiemannRochTop: a terminal stem cancels after basing a path segment. -/
lemma RiemannRochTop_segment_stem_cancellation
    {X : Type} [TopologicalSpace X] {o x y : X}
    (a : Path o x) (d : Path x y) (b : Path o y) :
    ((a.trans (d.trans b.symm)).trans b).Homotopic (a.trans d) := by
  apply (Path.Homotopic.trans_assoc a (d.trans b.symm) b).trans
  apply (Path.Homotopic.refl a).hcomp
  exact (Path.Homotopic.trans_assoc d b.symm b).trans
    (((Path.Homotopic.refl d).hcomp (Path.Homotopic.symm_trans b)).trans
      (Path.Homotopic.trans_refl d))

/-- RiemannRochTop: subdivision with vertex stems expresses a path by based segment loops. -/
lemma RiemannRochTop_concat_based_segments
    {X : Type} [TopologicalSpace X] (o : X) {n : ℕ}
    (p : Fin (n + 1) → X)
    (d : (k : Fin n) → Path (p k.castSucc) (p k.succ))
    (a : (k : Fin (n + 1)) → Path o (p k)) :
    ((Path.concat (fun _ : Fin (n + 1) ↦ o)
      (fun k ↦ (a k.castSucc).trans ((d k).trans (a k.succ).symm))).trans
        (a (Fin.last n))).Homotopic ((a 0).trans (Path.concat p d)) := by
  induction n with
  | zero =>
    simp only [Path.concat_zero]
    exact (Path.Homotopic.refl_trans (a 0)).trans (Path.Homotopic.trans_refl (a 0)).symm
  | succ n ih =>
    rw [Path.concat_succ, Path.concat_succ]
    have hi := ih (p ∘ Fin.castSucc) (fun k ↦ d k.castSucc)
      (fun k ↦ a k.castSucc)
    apply (Path.Homotopic.trans_assoc _ _ _).trans
    apply ((Path.Homotopic.refl _).hcomp
      (RiemannRochTop_segment_stem_cancellation
        (a (Fin.last n).castSucc) (d (Fin.last n)) (a (Fin.last (n + 1))))).trans
    apply (Path.Homotopic.trans_assoc _ _ _).symm.trans
    apply (hi.hcomp (Path.Homotopic.refl _)).trans
    exact Path.Homotopic.trans_assoc _ _ _

/-- RiemannRochTop: loop concatenation is the reversed product in the fundamental group convention. -/
lemma RiemannRochTop_concat_loop_class
    {X : Type} [TopologicalSpace X] (o : X) {n : ℕ} (d : Fin n → Path o o) :
    FundamentalGroup.fromPath ⟦Path.concat (fun _ : Fin (n + 1) ↦ o) d⟧ =
      (List.ofFn (fun k ↦ FundamentalGroup.fromPath ⟦d k⟧)).reverse.prod := by
  induction n with
  | zero =>
    simp only [Path.concat_zero, List.ofFn_zero, List.reverse_nil, List.prod_nil]
    rfl
  | succ n ih =>
    rw [Path.concat_succ, List.ofFn_succ', List.concat_eq_append, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.prod_cons]
    rw [← ih (fun k ↦ d k.castSucc)]
    rfl

/-- RiemannRochTop: a based polygonal chain is the product of its based segment classes. -/
lemma RiemannRochTop_concat_based_loop_class
    {X : Type} [TopologicalSpace X] (o : X) {n : ℕ}
    (p : Fin (n + 1) → X)
    (d : (k : Fin n) → Path (p k.castSucc) (p k.succ))
    (a : (k : Fin (n + 1)) → Path o (p k)) :
    FundamentalGroup.fromPath ⟦(a 0).trans ((Path.concat p d).trans (a (Fin.last n)).symm)⟧ =
      (List.ofFn (fun k ↦ FundamentalGroup.fromPath
        ⟦(a k.castSucc).trans ((d k).trans (a k.succ).symm)⟧)).reverse.prod := by
  let q := Path.concat (fun _ : Fin (n + 1) ↦ o)
    (fun k ↦ (a k.castSucc).trans ((d k).trans (a k.succ).symm))
  have h : ((a 0).trans ((Path.concat p d).trans (a (Fin.last n)).symm)).Homotopic q := by
    apply (Path.Homotopic.trans_assoc _ _ _).symm.trans
    apply ((RiemannRochTop_concat_based_segments o p d a).symm.hcomp
      (Path.Homotopic.refl (a (Fin.last n)).symm)).trans
    apply (Path.Homotopic.trans_assoc _ _ _).trans
    apply ((Path.Homotopic.refl q).hcomp (Path.Homotopic.trans_symm (a (Fin.last n)))).trans
    exact Path.Homotopic.trans_refl q
  have heq := congrArg FundamentalGroup.fromPath (Quotient.sound h)
  exact heq.trans (RiemannRochTop_concat_loop_class o _)

/-- RiemannRochTop: an upper diamond boundary segment factors through any finite chain on the same graph. -/
lemma RiemannRochTop_upper_diamond_chain_class (A : Set ℂ) (R L : ℝ)
    (hRL : 2 * R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    (o : {z : ℂ // z ∉ A}) {n : ℕ}
    (p : Fin (n + 1) → {z : ℂ // z ∉ A})
    (d : (k : Fin n) → Path (p k.castSucc) (p k.succ))
    (a : (k : Fin (n + 1)) → Path o (p k))
    (γ : Path (p 0) (p (Fin.last n)))
    (hγ : ∀ t, |(γ t : ℂ).re| + (γ t : ℂ).im = L)
    (hd : ∀ k t, |(d k t : ℂ).re| + (d k t : ℂ).im = L) :
    FundamentalGroup.fromPath ⟦(a 0).trans (γ.trans (a (Fin.last n)).symm)⟧ =
      (List.ofFn (fun k ↦ FundamentalGroup.fromPath
        ⟦(a k.castSucc).trans ((d k).trans (a k.succ).symm)⟧)).reverse.prod := by
  have hp : |(p 0 : ℂ).re| + (p 0 : ℂ).im = L := by simpa using hγ 0
  have hh := RiemannRochTop_upper_diamond_paths_homotopic A R L hRL hA γ
    (Path.concat p d) hγ (RiemannRochTop_concat_range_subset
      {z : {z : ℂ // z ∉ A} | |(z : ℂ).re| + (z : ℂ).im = L} p d hp hd)
  have hb := (Path.Homotopic.refl (a 0)).hcomp
    (hh.hcomp (Path.Homotopic.refl (a (Fin.last n)).symm))
  exact (congrArg FundamentalGroup.fromPath (Quotient.sound hb)).trans
    (RiemannRochTop_concat_based_loop_class o p d a)

/-- RiemannRochTop: the complement of upward slits contracts below their endpoints. -/
lemma RiemannRochTop_vertical_slits_contractible (A : Set ℂ) (h : ℝ)
    (hh : ∀ a ∈ A, h < a.im) :
    ContractibleSpace {z : ℂ // ∀ a ∈ A, z.re = a.re → z.im < a.im} := by
  let S := {z : ℂ // ∀ a ∈ A, z.re = a.re → z.im < a.im}
  let o : S := ⟨⟨0, h⟩, fun a ha _ ↦ hh a ha⟩
  let g : C(S, S) := ⟨fun z ↦ ⟨⟨(z : ℂ).re, h⟩, fun a ha _ ↦ hh a ha⟩,
    by apply Continuous.subtype_mk; simp only [Complex.mk_eq_add_mul_I]; dsimp [S]; fun_prop⟩
  have hm : ∀ (t : unitInterval) (z : S) (a : ℂ), a ∈ A → (z : ℂ).re = a.re →
      (1 - (t : ℝ)) * (z : ℂ).im + (t : ℝ) * h < a.im := by
    intro t z a ha hz
    have hc := (convex_Iio a.im) (z.property a ha hz) (hh a ha)
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
    simpa only [smul_eq_mul, Set.mem_Iio] using hc
  let H : ContinuousMap.Homotopy (ContinuousMap.id S) g := {
    toFun := fun p ↦ ⟨⟨(p.2 : ℂ).re,
      (1 - (p.1 : ℝ)) * (p.2 : ℂ).im + (p.1 : ℝ) * h⟩, hm p.1 p.2⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      simp only [Complex.mk_eq_add_mul_I]
      dsimp [S]
      fun_prop
    map_zero_left := by intro z; apply Subtype.ext; apply Complex.ext <;> simp
    map_one_left := by intro z; apply Subtype.ext; apply Complex.ext <;> simp [g] }
  let K : ContinuousMap.Homotopy g (ContinuousMap.const S o) := {
    toFun := fun p ↦ ⟨⟨(1 - (p.1 : ℝ)) * (p.2 : ℂ).re, h⟩, fun a ha _ ↦ hh a ha⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      simp only [Complex.mk_eq_add_mul_I]
      dsimp [S]
      fun_prop
    map_zero_left := by intro z; apply Subtype.ext; apply Complex.ext <;> simp [g]
    map_one_left := by intro z; apply Subtype.ext; apply Complex.ext <;> simp [o] }
  exact (contractible_iff_id_nullhomotopic S).mpr ⟨o, ⟨H.trans K⟩⟩

end HodgeLean.Foundations.Program
