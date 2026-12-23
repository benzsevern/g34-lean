module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part02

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

/-- RiemannRochTop: injective holomorphic germs into complex curves give biholomorphic coordinates. -/
lemma RiemannRochTop_injective_holomorphic_coordinates
    {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    (q : ℂ → Y) (x : ℂ) (hq : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q x)
    (s : Set ℂ) (hs : s ∈ 𝓝 x) (hi : Set.InjOn q s) :
    ∃ e : OpenPartialHomeomorph ℂ Y, x ∈ e.source ∧ e x = q x ∧
      (e : ℂ → Y) =ᶠ[𝓝 x] q ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e x ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (q x) := by
  let φ := chartAt ℂ (q x)
  have hx : q x ∈ φ.source := mem_chart_source ℂ (q x)
  have hφ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ (q x) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (q x)) hx
  have ha : AnalyticAt ℂ (φ ∘ q) x := (hφ.comp x hq).contDiffAt.analyticAt
  have hsource : ∀ᶠ z in 𝓝 x, q z ∈ φ.source :=
    hq.continuousAt (φ.open_source.mem_nhds hx)
  have hU : s ∩ q ⁻¹' φ.source ∈ 𝓝 x := inter_mem hs hsource
  have hiU : Set.InjOn (φ ∘ q) (s ∩ q ⁻¹' φ.source) := by
    intro a ha b hb hab
    exact hi ha.1 hb.1 (φ.injOn ha.2 hb.2 hab)
  obtain ⟨d, hdx, hd⟩ := RiemannRochTop_injective_analytic_local_homeomorph
    (φ ∘ q) x ha _ hU hiU
  let e := d.trans φ.symm
  have hemem : x ∈ e.source := by
    refine ⟨hdx, ?_⟩
    change d x ∈ φ.target
    rw [hd]
    exact φ.map_source hx
  have heq : (e : ℂ → Y) =ᶠ[𝓝 x] q := by
    filter_upwards [hsource] with z hz
    change φ.symm (d z) = q z
    rw [hd]
    exact φ.left_inv hz
  have hda : AnalyticAt ℂ d x := by rw [hd]; exact ha
  have hdi : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d.symm (φ (q x)) := by
    have h : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d.symm (d x) :=
      (RiemannRochTop_analytic_local_homeomorph_inverse d x hdx hda).contDiffAt.contMDiffAt
    simpa only [hd, Function.comp_apply] using h
  refine ⟨e, hemem, heq.eq_of_nhds, heq, hq.congr_of_eventuallyEq heq, ?_⟩
  exact hdi.comp (q x) hφ

/-- RiemannRochTop: deformation to a nonzero complex derivative avoids the origin locally. -/
lemma RiemannRochTop_linear_deformation_ne_zero
    (f : ℂ → ℂ) (a : ℂ) (hf : HasDerivAt f a 0) (hf0 : f 0 = 0) (ha : a ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Set.Icc (0 : ℝ) 1, z ≠ 0 →
      (1 - t) • (a * z) + t • f z ≠ 0 := by
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z - a * z‖ ≤ (‖a‖ / 2) * ‖z‖ := by
    simpa only [hf0, sub_zero, smul_eq_mul, mul_comm] using
      hf.isLittleO.bound (half_pos (norm_pos_iff.mpr ha))
  filter_upwards [hb] with z hz
  intro t ht hz0 hzero
  have hbound : ‖t • (f z - a * z)‖ ≤ (‖a‖ / 2) * ‖z‖ := by
    calc
      ‖t • (f z - a * z)‖ = t * ‖f z - a * z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ 1 * ‖f z - a * z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ ≤ (‖a‖ / 2) * ‖z‖ := by simpa only [one_mul] using hz
  have hform : (1 - t) • (a * z) + t • f z = a * z + t • (f z - a * z) := by
    module
  have heq : a * z = -(t • (f z - a * z)) :=
    eq_neg_of_add_eq_zero_left (hform.symm.trans hzero)
  have hnorm : ‖a‖ * ‖z‖ ≤ (‖a‖ / 2) * ‖z‖ := by
    rw [← norm_mul, heq, norm_neg]
    exact hbound
  have hpos : 0 < ‖a‖ * ‖z‖ := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hz0)
  nlinarith

/-- RiemannRochTop: a regular analytic germ deforms to its derivative on a punctured disk. -/
lemma RiemannRochTop_punctured_disk_linear_deformation
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (hd : deriv f 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      ∃ H : C(unitInterval × {z : ℂ // ‖z‖ < r ∧ z ≠ 0}, {z : ℂ // z ≠ 0}),
        ∀ z : {z : ℂ // ‖z‖ < r ∧ z ≠ 0},
          (H (0, z) : ℂ) = deriv f 0 * z ∧ (H (1, z) : ℂ) = f z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.eventually_analyticAt.and
      (RiemannRochTop_linear_deformation_ne_zero f (deriv f 0)
        hf.differentiableAt.hasDerivAt hf0 hd))
  let U := {z : ℂ // ‖z‖ < r ∧ z ≠ 0}
  have hU : ∀ z : U, (z : ℂ) ∈ Metric.ball 0 r := by
    intro z
    simpa only [Metric.mem_ball, dist_zero_right] using z.property.1
  have hc : Continuous (fun z : U ↦ f z) := by
    have hfc : ContinuousOn f (Metric.ball 0 r) :=
      fun z hz ↦ (hball z hz).1.continuousAt.continuousWithinAt
    exact hfc.comp_continuous continuous_subtype_val hU
  let H : C(unitInterval × U, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) • (deriv f 0 * (p.2 : ℂ)) + (p.1 : ℝ) • f p.2,
      (hball p.2 (hU p.2)).2 p.1 p.1.property p.2.property.2⟩, by
        apply Continuous.subtype_mk
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul (hc.comp continuous_snd))⟩
  refine ⟨r, hr, H, ?_⟩
  intro z
  constructor <;> simp [H]

/-- RiemannRochTop: multiplication by a nonzero complex scalar deforms to the identity off zero. -/
lemma RiemannRochTop_scalar_deformation (a : ℂ) (ha : a ≠ 0) :
    ∃ H : C(unitInterval × {z : ℂ // z ≠ 0}, {z : ℂ // z ≠ 0}),
      ∀ z : {z : ℂ // z ≠ 0}, (H (0, z) : ℂ) = z ∧ (H (1, z) : ℂ) = a * z := by
  let H : C(unitInterval × {z : ℂ // z ≠ 0}, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨Complex.exp ((p.1 : ℝ) * Complex.log a) * (p.2 : ℂ),
      mul_ne_zero (Complex.exp_ne_zero _) p.2.property⟩, by
        apply Continuous.subtype_mk
        fun_prop⟩
  refine ⟨H, ?_⟩
  intro z
  constructor <;> simp [H, Complex.exp_log ha]

/-- RiemannRochTop: a regular analytic germ is homotopic to inclusion on a punctured disk. -/
lemma RiemannRochTop_regular_germ_punctured_homotopy
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (hd : deriv f 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      ∃ j g : C({z : ℂ // ‖z‖ < r ∧ z ≠ 0}, {z : ℂ // z ≠ 0}),
        (∀ z, (j z : ℂ) = z ∧ (g z : ℂ) = f z) ∧ ContinuousMap.Homotopic j g := by
  obtain ⟨r, hr, H, hH⟩ := RiemannRochTop_punctured_disk_linear_deformation f hf hf0 hd
  obtain ⟨S, hS⟩ := RiemannRochTop_scalar_deformation (deriv f 0) hd
  let U := {z : ℂ // ‖z‖ < r ∧ z ≠ 0}
  let j : C(U, {z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ ⟨z, z.property.2⟩, continuous_subtype_val.subtype_mk _⟩
  let m : C(U, {z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ H (0, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let g : C(U, {z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ H (1, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let A : ContinuousMap.Homotopy j m := {
    toFun := fun p ↦ S (p.1, j p.2)
    continuous_toFun := S.continuous.comp
      (continuous_fst.prodMk (j.continuous.comp continuous_snd))
    map_zero_left := fun z ↦ Subtype.ext (hS (j z)).1
    map_one_left := fun z ↦ Subtype.ext ((hS (j z)).2.trans (hH z).1.symm) }
  let B : ContinuousMap.Homotopy m g := {
    toContinuousMap := H
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl }
  exact ⟨r, hr, j, g, fun z ↦ ⟨rfl, (hH z).2⟩, ⟨A.trans B⟩⟩

/-- RiemannRochTop: injective analytic coordinate changes preserve punctured-disk inclusions up to homotopy. -/
lemma RiemannRochTop_injective_germ_punctured_homotopy
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (s : Set ℂ) (hs : s ∈ 𝓝 (0 : ℂ)) (hi : Set.InjOn f s) :
    ∃ r : ℝ, 0 < r ∧
      ∃ j g : C({z : ℂ // ‖z‖ < r ∧ z ≠ 0}, {z : ℂ // z ≠ 0}),
        (∀ z, (j z : ℂ) = z ∧ (g z : ℂ) = f z) ∧ ContinuousMap.Homotopic j g := by
  obtain ⟨e, he0, he⟩ := RiemannRochTop_injective_analytic_local_homeomorph f 0 hf s hs hi
  have hehol : AnalyticAt ℂ e 0 := by rw [he]; exact hf
  have hd := RiemannRochTop_local_homeomorph_deriv_ne_zero e 0 he0 hehol
  rw [he] at hd
  exact RiemannRochTop_regular_germ_punctured_homotopy f hf hf0 hd

/-- RiemannRochTop: a continuous deformation fixing a point stays uniformly in its neighborhoods. -/
lemma RiemannRochTop_deformation_uniform_nhds
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) (x : X) (y : Y) (hH : ∀ t, H (t, x) = y)
    (U : Set Y) (hU : U ∈ 𝓝 y) :
    ∀ᶠ z in 𝓝 x, ∀ t : unitInterval, H (t, z) ∈ U := by
  obtain ⟨V, hVU, hV, hyV⟩ := mem_nhds_iff.mp hU
  have hpre : (Set.univ : Set unitInterval) ×ˢ ({x} : Set X) ⊆ H ⁻¹' V := by
    rintro ⟨t, z⟩ ⟨_, hz⟩
    have hz' : z = x := hz
    change H (t, z) ∈ V
    rw [hz', hH t]
    exact hyV
  obtain ⟨A, B, _, hB, hA, hxB, hAB⟩ := generalized_tube_lemma
    isCompact_univ isCompact_singleton (hV.preimage H.continuous) hpre
  filter_upwards [hB.mem_nhds (hxB (Set.mem_singleton x))] with z hz
  intro t
  exact hVU (hAB ⟨hA (Set.mem_univ t), hz⟩)

/-- RiemannRochTop: the deformation of a regular analytic germ extends across its center. -/
lemma RiemannRochTop_regular_germ_disk_deformation
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (hd : deriv f 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ H : C(unitInterval × {z : ℂ // ‖z‖ < r}, ℂ),
      (∀ z, H (0, z) = z ∧ H (1, z) = f z) ∧
      ∀ t z, H (t, z) = 0 ↔ (z : ℂ) = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.eventually_analyticAt.and
      (RiemannRochTop_linear_deformation_ne_zero f (deriv f 0)
        hf.differentiableAt.hasDerivAt hf0 hd))
  let U := {z : ℂ // ‖z‖ < r}
  have hU : ∀ z : U, (z : ℂ) ∈ Metric.ball 0 r := by
    intro z
    simpa only [Metric.mem_ball, dist_zero_right] using z.property
  let j : C(U, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let m : C(U, ℂ) := ⟨fun z ↦ deriv f 0 * z, continuous_const.mul continuous_subtype_val⟩
  let g : C(U, ℂ) := ⟨fun z ↦ f z, by
    have hfc : ContinuousOn f (Metric.ball 0 r) :=
      fun z hz ↦ (hball z hz).1.continuousAt.continuousWithinAt
    exact hfc.comp_continuous continuous_subtype_val hU⟩
  let A : ContinuousMap.Homotopy j m := {
    toFun := fun p ↦ Complex.exp ((p.1 : ℝ) * Complex.log (deriv f 0)) * j p.2
    continuous_toFun := by fun_prop
    map_zero_left := fun z ↦ by simp [j]
    map_one_left := fun z ↦ by simp [m, j, Complex.exp_log hd] }
  let B : ContinuousMap.Homotopy m g := {
    toFun := fun p ↦ (1 - (p.1 : ℝ)) • m p.2 + (p.1 : ℝ) • g p.2
    continuous_toFun := by fun_prop
    map_zero_left := fun z ↦ by simp [m]
    map_one_left := fun z ↦ by simp }
  refine ⟨r, hr, (A.trans B).toContinuousMap,
    fun z ↦ ⟨(A.trans B).map_zero_left z, (A.trans B).map_one_left z⟩, ?_⟩
  intro t z
  change (A.trans B) (t, z) = 0 ↔ (z : ℂ) = 0
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs with ht
  · change Complex.exp _ * (z : ℂ) = 0 ↔ (z : ℂ) = 0
    simp only [mul_eq_zero, Complex.exp_ne_zero, false_or]
  · constructor
    · intro hz
      by_contra hne
      exact (hball z (hU z)).2 _ (unitInterval.two_mul_sub_one_mem_iff.2
        ⟨(not_le.mp ht).le, t.property.2⟩) hne hz
    · intro hz
      change (1 - (2 * (t : ℝ) - 1)) • (deriv f 0 * (z : ℂ)) +
        (2 * (t : ℝ) - 1) • f z = 0
      simp only [hz, hf0, mul_zero, smul_zero, add_zero]

/-- RiemannRochTop: regular analytic germs deform to inclusion inside any punctured neighborhood. -/
lemma RiemannRochTop_regular_germ_homotopy_in_nhds
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (hd : deriv f 0 ≠ 0)
    (V : Set ℂ) (hV : V ∈ 𝓝 (0 : ℂ)) :
    ∃ r : ℝ, 0 < r ∧
      ∃ j g : C({z : ℂ // ‖z‖ < r ∧ z ≠ 0}, {z : ℂ // z ∈ V ∧ z ≠ 0}),
        (∀ z, (j z : ℂ) = z ∧ (g z : ℂ) = f z) ∧ ContinuousMap.Homotopic j g := by
  obtain ⟨r, hr, H, hend, hzero⟩ := RiemannRochTop_regular_germ_disk_deformation f hf hf0 hd
  let z₀ : {z : ℂ // ‖z‖ < r} := ⟨0, by simpa using hr⟩
  have hfix : ∀ t, H (t, z₀) = 0 := fun t ↦ (hzero t z₀).mpr rfl
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.mp
    (RiemannRochTop_deformation_uniform_nhds H z₀ 0 hfix V hV)
  let U := {z : ℂ // ‖z‖ < min r δ ∧ z ≠ 0}
  let i : C(U, {z : ℂ // ‖z‖ < r}) :=
    ⟨fun z ↦ ⟨z, lt_of_lt_of_le z.property.1 (min_le_left r δ)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hsmall : ∀ z : U, i z ∈ Metric.ball z₀ δ := by
    intro z
    change dist (z : ℂ) 0 < δ
    rw [dist_zero_right]
    exact lt_of_lt_of_le z.property.1 (min_le_right r δ)
  let K : C(unitInterval × U, {z : ℂ // z ∈ V ∧ z ≠ 0}) :=
    ⟨fun p ↦ ⟨H (p.1, i p.2), hδball (i p.2) (hsmall p.2) p.1,
      fun hz ↦ p.2.property.2 ((hzero p.1 (i p.2)).mp hz)⟩,
      (H.continuous.comp (continuous_fst.prodMk
        (i.continuous.comp continuous_snd))).subtype_mk _⟩
  let j : C(U, {z : ℂ // z ∈ V ∧ z ≠ 0}) :=
    ⟨fun z ↦ K (0, z), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let g : C(U, {z : ℂ // z ∈ V ∧ z ≠ 0}) :=
    ⟨fun z ↦ K (1, z), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨min r δ, lt_min hr hδ, j, g, ?_, ?_⟩
  · intro z
    exact ⟨(hend (i z)).1, (hend (i z)).2⟩
  · exact ⟨{
      toContinuousMap := K
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }⟩

/-- RiemannRochTop: injective analytic germs deform to inclusion within punctured neighborhoods. -/
lemma RiemannRochTop_injective_germ_homotopy_in_nhds
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (s : Set ℂ) (hs : s ∈ 𝓝 (0 : ℂ)) (hi : Set.InjOn f s)
    (V : Set ℂ) (hV : V ∈ 𝓝 (0 : ℂ)) :
    ∃ r : ℝ, 0 < r ∧
      ∃ j g : C({z : ℂ // ‖z‖ < r ∧ z ≠ 0}, {z : ℂ // z ∈ V ∧ z ≠ 0}),
        (∀ z, (j z : ℂ) = z ∧ (g z : ℂ) = f z) ∧ ContinuousMap.Homotopic j g := by
  obtain ⟨e, he0, he⟩ := RiemannRochTop_injective_analytic_local_homeomorph f 0 hf s hs hi
  have hehol : AnalyticAt ℂ e 0 := by rw [he]; exact hf
  have hd := RiemannRochTop_local_homeomorph_deriv_ne_zero e 0 he0 hehol
  rw [he] at hd
  exact RiemannRochTop_regular_germ_homotopy_in_nhds f hf hf0 hd V hV

/-- RiemannRochTop: normalized analytic charts give homotopic inverse coordinates near a puncture. -/
lemma RiemannRochTop_inverse_charts_punctured_homotopy
    {X : Type} [TopologicalSpace X]
    (d e : OpenPartialHomeomorph X ℂ) (x : X)
    (hdx : x ∈ d.source) (hex : x ∈ e.source) (hd0 : d x = 0) (he0 : e x = 0)
    (ha : AnalyticAt ℂ (e ∘ d.symm) 0)
    (U : Set X) (hU : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧
      ∃ j g : C({z : ℂ // ‖z‖ < r ∧ z ≠ 0}, {y : X // y ∈ U ∧ y ≠ x}),
        (∀ z, (j z : X) = e.symm z ∧ (g z : X) = d.symm z) ∧
        ContinuousMap.Homotopic j g := by
  have hdT : (0 : ℂ) ∈ d.target := hd0 ▸ d.map_source hdx
  have heT : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hex
  have hdI : d.symm 0 = x := by rw [← hd0, d.left_inv hdx]
  have heI : e.symm 0 = x := by rw [← he0, e.left_inv hex]
  let a := d.symm.trans e
  have ha0 : (0 : ℂ) ∈ a.source := by
    refine ⟨hdT, ?_⟩
    change d.symm 0 ∈ e.source
    rw [hdI]
    exact hex
  have haz : a 0 = 0 := by change e (d.symm 0) = 0; rw [hdI, he0]
  have han : AnalyticAt ℂ a 0 := ha
  let V : Set ℂ := e.target ∩ e.symm ⁻¹' U
  have hV : V ∈ 𝓝 (0 : ℂ) := by
    apply inter_mem (e.open_target.mem_nhds heT)
    have hc : ContinuousAt e.symm 0 := e.continuousAt_symm heT
    exact hc.preimage_mem_nhds (by simpa only [heI] using hU)
  obtain ⟨r, hr, j, g, hjg, ⟨H⟩⟩ :=
    RiemannRochTop_injective_germ_homotopy_in_nhds a han haz
      a.source (a.open_source.mem_nhds ha0) a.injOn V hV
  obtain ⟨s, hs, hsb⟩ := Metric.mem_nhds_iff.mp (a.open_source.mem_nhds ha0)
  let W := {z : ℂ // ‖z‖ < min r s ∧ z ≠ 0}
  let i : C(W, {z : ℂ // ‖z‖ < r ∧ z ≠ 0}) :=
    ⟨fun z ↦ ⟨z, lt_of_lt_of_le z.property.1 (min_le_left r s), z.property.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hi : ∀ z : W, (z : ℂ) ∈ a.source := by
    intro z
    apply hsb
    simpa only [Metric.mem_ball, dist_zero_right] using
      lt_of_lt_of_le z.property.1 (min_le_right r s)
  have hm : ∀ z : {z : ℂ // z ∈ V ∧ z ≠ 0}, e.symm z ∈ U ∧ e.symm z ≠ x := by
    intro z
    refine ⟨z.property.1.2, ?_⟩
    intro hz
    apply z.property.2
    calc
      (z : ℂ) = e (e.symm z) := (e.right_inv z.property.1.1).symm
      _ = 0 := by rw [hz, he0]
  let q : C({z : ℂ // z ∈ V ∧ z ≠ 0}, {y : X // y ∈ U ∧ y ≠ x}) :=
    ⟨fun z ↦ ⟨e.symm z, hm z⟩,
      (e.continuousOn_invFun.comp_continuous continuous_subtype_val
        (fun z ↦ z.property.1.1)).subtype_mk hm⟩
  refine ⟨min r s, lt_min hr hs, q.comp (j.comp i), q.comp (g.comp i), ?_, ?_⟩
  · intro z
    constructor
    · change e.symm (j (i z)) = e.symm z
      rw [(hjg (i z)).1]; rfl
    · change e.symm (g (i z)) = d.symm z
      rw [(hjg (i z)).2]
      exact e.left_inv (hi z).2
  · exact ⟨((ContinuousMap.Homotopy.refl q).comp H).compContinuousMap i⟩

/-- RiemannRochTop: holomorphic inverse charts are homotopic away from any finite puncture set. -/
lemma RiemannRochTop_sphere_charts_homotopy
    (d e : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (x : OnePoint ℂ)
    (hdx : x ∈ d.source) (hex : x ∈ e.source) (hd0 : d x = 0) (he0 : e x = 0)
    (hd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d.symm 0)
    (he : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e x)
    (B : Set (OnePoint ℂ)) (hB : B.Finite) :
    ∃ r : ℝ, 0 < r ∧ ∃ j g : C({z : ℂ // ‖z‖ < r ∧ z ≠ 0}, ↥Bᶜ),
      (∀ z, (j z : OnePoint ℂ) = e.symm z ∧ (g z : OnePoint ℂ) = d.symm z) ∧
      ContinuousMap.Homotopic j g := by
  have hdI : d.symm 0 = x := by rw [← hd0, d.left_inv hdx]
  have he' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e (d.symm 0) := by
    simpa only [hdI] using he
  have ha : AnalyticAt ℂ (e ∘ d.symm) 0 := (he'.comp 0 hd).contDiffAt.analyticAt
  let U := (B \ {x})ᶜ
  have hU : U ∈ 𝓝 x := hB.sdiff.isClosed.isOpen_compl.mem_nhds (by simp [U])
  obtain ⟨r, hr, j, g, hjg, ⟨H⟩⟩ :=
    RiemannRochTop_inverse_charts_punctured_homotopy d e x hdx hex hd0 he0 ha U hU
  have hm : ∀ y : {y : OnePoint ℂ // y ∈ U ∧ y ≠ x}, (y : OnePoint ℂ) ∈ Bᶜ := by
    intro y hy
    exact y.property.1 ⟨hy, y.property.2⟩
  let q : C({y : OnePoint ℂ // y ∈ U ∧ y ≠ x}, ↥Bᶜ) :=
    ⟨fun y ↦ ⟨y, hm y⟩, continuous_subtype_val.subtype_mk hm⟩
  exact ⟨r, hr, q.comp j, q.comp g, hjg,
    ⟨(ContinuousMap.Homotopy.refl q).comp H⟩⟩

/-- RiemannRochTop: positive circular turns define loops in every punctured disk containing them. -/
lemma RiemannRochTop_positive_circle_path (r : ℝ) (w : ℂ)
    (hw : ‖w‖ < r) (hw0 : w ≠ 0) :
    ∃ p : Path (⟨w, hw, hw0⟩ : {z : ℂ // ‖z‖ < r ∧ z ≠ 0}) ⟨w, hw, hw0⟩,
      ∀ t, (p t : ℂ) =
        Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w := by
  let q : unitInterval → ℂ := fun t ↦
    Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w
  have hq : ∀ t, ‖q t‖ < r ∧ q t ≠ 0 := by
    intro t
    refine ⟨?_, mul_ne_zero (Complex.exp_ne_zero _) hw0⟩
    simpa only [q, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] using hw
  refine ⟨{
    toFun := fun t ↦ ⟨q t, hq t⟩
    continuous_toFun := (by fun_prop : Continuous q).subtype_mk hq
    source' := Subtype.ext (by simp [q])
    target' := Subtype.ext (by simp [q, Complex.exp_two_pi_mul_I]) }, fun _ ↦ rfl⟩

/-- RiemannRochTop: positive radial shrinking is homotopic to the identity on a punctured disk. -/
lemma RiemannRochTop_punctured_disk_shrink_homotopy (r a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ j g : C({z : ℂ // ‖z‖ < r ∧ z ≠ 0}, {z : ℂ // ‖z‖ < r ∧ z ≠ 0}),
      (∀ z, (j z : ℂ) = z ∧ (g z : ℂ) = (a : ℂ) * z) ∧
      ContinuousMap.Homotopic j g := by
  let W := {z : ℂ // ‖z‖ < r ∧ z ≠ 0}
  let b : unitInterval → ℝ := fun t ↦ 1 - (t : ℝ) + (t : ℝ) * a
  have hb : ∀ t, 0 < b t ∧ b t ≤ 1 := by
    intro t
    have h₁ := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr ha1)
    have h₂ := mul_nonneg t.property.1 (sub_nonneg.mpr ha1)
    dsimp [b]
    constructor <;> nlinarith
  have hm : ∀ p : unitInterval × W,
      ‖(b p.1 : ℂ) * (p.2 : ℂ)‖ < r ∧ (b p.1 : ℂ) * (p.2 : ℂ) ≠ 0 := by
    intro p
    constructor
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hb p.1).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hb p.1).2) p.2.property.1
    · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hb p.1).1.ne') p.2.property.2
  let K : C(unitInterval × W, W) :=
    ⟨fun p ↦ ⟨(b p.1 : ℂ) * (p.2 : ℂ), hm p⟩,
      (by dsimp [b, W]; fun_prop : Continuous
        (fun p : unitInterval × W ↦ (b p.1 : ℂ) * (p.2 : ℂ))).subtype_mk hm⟩
  let j : C(W, W) :=
    ⟨fun z ↦ K (0, z), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let g : C(W, W) :=
    ⟨fun z ↦ K (1, z), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨j, g, ?_, ?_⟩
  · intro z
    simp [j, g, K, b]
  · exact ⟨{
      toContinuousMap := K
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }⟩

/-- RiemannRochTop: a homotopy compares based loops by the path traced by their basepoint. -/
lemma RiemannRochTop_homotopy_loop_conjugacy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (x : X) (p : Path x x) :
    ((H.evalAt x).symm.trans ((p.map f.continuous).trans (H.evalAt x))).Homotopic
      (p.map g.continuous) := by
  have h := (Path.Homotopic.refl (H.evalAt x).symm).hcomp
    (Path.Homotopic.map_trans_evalAt H p)
  have ha := (Path.Homotopic.trans_assoc (H.evalAt x).symm (H.evalAt x)
    (p.map g.continuous)).symm
  have hb := (Path.Homotopic.symm_trans (H.evalAt x)).hcomp
    (Path.Homotopic.refl (p.map g.continuous))
  exact h.trans (ha.trans (hb.trans (Path.Homotopic.refl_trans (p.map g.continuous))))

/-- RiemannRochTop: injective analytic coordinate changes conjugate loops within punctured neighborhoods. -/
lemma RiemannRochTop_coordinate_loop_conjugacy
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (s : Set ℂ) (hs : s ∈ 𝓝 (0 : ℂ)) (hi : Set.InjOn f s)
    (V : Set ℂ) (hV : V ∈ 𝓝 (0 : ℂ)) :
    ∃ r : ℝ, 0 < r ∧
      ∃ j g : C({z : ℂ // ‖z‖ < r ∧ z ≠ 0}, {z : ℂ // z ∈ V ∧ z ≠ 0}),
        (∀ z, (j z : ℂ) = z ∧ (g z : ℂ) = f z) ∧
        ∀ x, ∃ a : Path (j x) (g x), ∀ p : Path x x,
          (a.symm.trans ((p.map j.continuous).trans a)).Homotopic
            (p.map g.continuous) := by
  obtain ⟨e, he0, he⟩ := RiemannRochTop_injective_analytic_local_homeomorph f 0 hf s hs hi
  have hehol : AnalyticAt ℂ e 0 := by rw [he]; exact hf
  have hd := RiemannRochTop_local_homeomorph_deriv_ne_zero e 0 he0 hehol
  rw [he] at hd
  obtain ⟨r, hr, j, g, hjg, ⟨H⟩⟩ :=
    RiemannRochTop_regular_germ_homotopy_in_nhds f hf hf0 hd V hV
  exact ⟨r, hr, j, g, hjg, fun x ↦ ⟨H.evalAt x,
    fun p ↦ RiemannRochTop_homotopy_loop_conjugacy H x p⟩⟩

/-- RiemannRochTop: transport in a covering commutes with continuous maps over its base. -/
lemma RiemannRochTop_monodromy_naturality
    {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
    (f : U → X) (hf : IsCoveringMap f) (T : C(U, U)) (hT : ∀ u, f (T u) = f u)
    {x y : X} (c : Path x y) (u : f ⁻¹' {x}) :
    (hf.monodromy ⟦c⟧ ⟨T u, (hT u).trans u.property⟩ : U) = T (hf.monodromy ⟦c⟧ u) := by
  let Γ := hf.liftPath c u (c.source.trans u.property.symm)
  have hΓ : f ∘ Γ = c := hf.liftPath_lifts c u (c.source.trans u.property.symm)
  have hΓ0 : Γ 0 = u := hf.liftPath_zero c u (c.source.trans u.property.symm)
  let Δ : C(unitInterval, U) := T.comp Γ
  have hΔ : f ∘ Δ = c := funext fun t ↦ (hT (Γ t)).trans (congrFun hΓ t)
  have hΔ0 : Δ 0 = T u := congrArg T hΓ0
  have h₁ := hf.monodromy_eq_apply_one (e := u) hΓ hΓ0
  have h₂ := hf.monodromy_eq_apply_one (e := ⟨T u, (hT u).trans u.property⟩) hΔ hΔ0
  exact h₂.trans (congrArg T h₁.symm)

/-- RiemannRochTop: homotopy-commutative path squares transport deck endpoints. -/
lemma RiemannRochTop_monodromy_path_square
    {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
    (f : U → X) (hf : IsCoveringMap f) (T : C(U, U)) (hT : ∀ u, f (T u) = f u)
    {x y : X} (c : Path x x) (d : Path y y) (a : Path x y)
    (h : (c.trans a).Homotopic (a.trans d)) (u : f ⁻¹' {x})
    (hloop : (hf.monodromy ⟦c⟧ u : U) = T u) :
    (hf.monodromy ⟦d⟧ (hf.monodromy ⟦a⟧ u) : U) = T (hf.monodromy ⟦a⟧ u) := by
  have heq : (⟦c.trans a⟧ : Path.Homotopic.Quotient x y) = ⟦a.trans d⟧ := Quotient.sound h
  have htransport := congrArg (fun p : Path.Homotopic.Quotient x y ↦ hf.monodromy p u) heq
  change hf.monodromy ((Path.Homotopic.Quotient.mk c).trans (.mk a)) u =
    hf.monodromy ((Path.Homotopic.Quotient.mk a).trans (.mk d)) u at htransport
  rw [hf.monodromy_trans_apply, hf.monodromy_trans_apply] at htransport
  have hu : hf.monodromy (Path.Homotopic.Quotient.mk c) u =
      ⟨T u, (hT u).trans u.property⟩ := Subtype.ext hloop
  rw [hu] at htransport
  exact (congrArg Subtype.val htransport).symm.trans
    (RiemannRochTop_monodromy_naturality f hf T hT a u)

/-- RiemannRochTop: adjoining a stem transports the deck endpoint of a loop. -/
lemma RiemannRochTop_monodromy_conjugated_loop
    {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
    (f : U → X) (hf : IsCoveringMap f) (T : C(U, U)) (hT : ∀ u, f (T u) = f u)
    {x y : X} (a : Path x y) (d : Path y y) (u : f ⁻¹' {x})
    (hloop : (hf.monodromy ⟦a.trans (d.trans a.symm)⟧ u : U) = T u) :
    (hf.monodromy ⟦d⟧ (hf.monodromy ⟦a⟧ u) : U) = T (hf.monodromy ⟦a⟧ u) := by
  have h : ((a.trans (d.trans a.symm)).trans a).Homotopic (a.trans d) := by
    apply (Path.Homotopic.trans_assoc a (d.trans a.symm) a).trans
    apply (Path.Homotopic.refl a).hcomp
    exact (Path.Homotopic.trans_assoc d a.symm a).trans
      (((Path.Homotopic.refl d).hcomp (Path.Homotopic.symm_trans a)).trans
        (Path.Homotopic.trans_refl d))
  exact RiemannRochTop_monodromy_path_square f hf T hT
    (a.trans (d.trans a.symm)) d a h u hloop

/-- RiemannRochTop: free homotopies preserve deck endpoints after transport of the initial point. -/
lemma RiemannRochTop_monodromy_homotopy
    {X U Z : Type} [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace Z]
    (f : U → X) (hf : IsCoveringMap f) (T : C(U, U)) (hT : ∀ u, f (T u) = f u)
    {j g : C(Z, X)} (H : ContinuousMap.Homotopy j g) (x : Z) (p : Path x x)
    (u : f ⁻¹' {j x})
    (hloop : (hf.monodromy ⟦p.map j.continuous⟧ u : U) = T u) :
    let v := hf.monodromy ⟦H.evalAt x⟧ u
    (hf.monodromy ⟦p.map g.continuous⟧ v : U) = T v := by
  have heq : (⟦(p.map j.continuous).trans (H.evalAt x)⟧ :
      Path.Homotopic.Quotient (j x) (g x)) =
      ⟦(H.evalAt x).trans (p.map g.continuous)⟧ :=
    Quotient.sound (Path.Homotopic.map_trans_evalAt H p)
  have htransport := congrArg (fun c : Path.Homotopic.Quotient (j x) (g x) ↦
    hf.monodromy c u) heq
  change hf.monodromy ((Path.Homotopic.Quotient.mk (p.map j.continuous)).trans
    (.mk (H.evalAt x))) u = hf.monodromy
      ((Path.Homotopic.Quotient.mk (H.evalAt x)).trans (.mk (p.map g.continuous))) u
    at htransport
  rw [hf.monodromy_trans_apply, hf.monodromy_trans_apply] at htransport
  have hu : hf.monodromy (Path.Homotopic.Quotient.mk (p.map j.continuous)) u =
      ⟨T u, (hT u).trans u.property⟩ := Subtype.ext hloop
  rw [hu] at htransport
  exact (congrArg Subtype.val htransport).symm.trans
    (RiemannRochTop_monodromy_naturality f hf T hT (H.evalAt x) u)

/-- RiemannRochTop: free homotopies over a covering locus transfer reference lifts with their deck endpoints. -/
lemma RiemannRochTop_coveringOn_homotopy_lift
    {X U Z : Type} [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace Z]
    (f : U → X) (B : Set X) (hf : IsCoveringMapOn f Bᶜ)
    (T : C(U, U)) (hT : ∀ u, f (T u) = f u)
    {j g : C(Z, ↥Bᶜ)} (H : ContinuousMap.Homotopy j g) (x : Z) (p : Path x x)
    (Δ : C(unitInterval, U)) (hΔ : ∀ t, f (Δ t) = (j (p t) : X))
    (hend : Δ 1 = T (Δ 0)) :
    ∃ Γ : C(unitInterval, U), (∀ t, f (Γ t) = (g (p t) : X)) ∧ Γ 1 = T (Γ 0) := by
  let f' := Bᶜ.restrictPreimage f
  have hf' : IsCoveringMap f' := hf.isCoveringMap_restrictPreimage
  have hTm : ∀ z : f ⁻¹' Bᶜ, T z ∈ f ⁻¹' Bᶜ := by
    intro z
    change f (T z) ∈ Bᶜ
    rw [hT]
    exact z.property
  let T' : C(↥(f ⁻¹' Bᶜ), ↥(f ⁻¹' Bᶜ)) :=
    ⟨fun z ↦ ⟨T z, hTm z⟩, (T.continuous.comp continuous_subtype_val).subtype_mk hTm⟩
  have hT' : ∀ u, f' (T' u) = f' u := fun u ↦ Subtype.ext (hT u)
  have hΔm : ∀ t, Δ t ∈ f ⁻¹' Bᶜ := by
    intro t
    change f (Δ t) ∈ Bᶜ
    rw [hΔ t]
    exact (j (p t)).property
  let Δ' : C(unitInterval, ↥(f ⁻¹' Bᶜ)) :=
    ⟨fun t ↦ ⟨Δ t, hΔm t⟩, Δ.continuous.subtype_mk hΔm⟩
  have hΔ' : f' ∘ Δ' = p.map j.continuous := funext fun t ↦ Subtype.ext (hΔ t)
  let u : f' ⁻¹' {j x} := ⟨Δ' 0, (congrFun hΔ' 0).trans (congrArg j p.source)⟩
  have hloop : (hf'.monodromy ⟦p.map j.continuous⟧ u : f ⁻¹' Bᶜ) = T' u :=
    (hf'.monodromy_eq_apply_one (e := u) hΔ' rfl).trans (Subtype.ext hend)
  let v := hf'.monodromy ⟦H.evalAt x⟧ u
  let d := p.map g.continuous
  let Γ' := hf'.liftPath d v (d.source.trans v.property.symm)
  have hΓ' : f' ∘ Γ' = d := hf'.liftPath_lifts d v (d.source.trans v.property.symm)
  have hΓ0 : Γ' 0 = v := hf'.liftPath_zero d v (d.source.trans v.property.symm)
  have htransport := RiemannRochTop_monodromy_homotopy f' hf' T' hT' H x p u hloop
  have hΓ1 : Γ' 1 = T' v :=
    (hf'.monodromy_eq_apply_one (e := v) hΓ' hΓ0).symm.trans htransport
  refine ⟨⟨fun t ↦ (Γ' t : U), continuous_subtype_val.comp Γ'.continuous⟩,
    fun t ↦ congrArg Subtype.val (congrFun hΓ' t), ?_⟩
  exact congrArg Subtype.val (hΓ1.trans (congrArg T' hΓ0.symm))

/-- RiemannRochTop: a lifted stem-conjugated loop gives a local lift with the same deck endpoint. -/
lemma RiemannRochTop_coveringOn_conjugated_loop_lift
    {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
    (f : U → X) (B : Set X) (hf : IsCoveringMapOn f Bᶜ)
    (T : C(U, U)) (hT : ∀ u, f (T u) = f u)
    {x y : ↥Bᶜ} (a : Path x y) (d : Path y y)
    (Δ : C(unitInterval, U))
    (hΔ : ∀ t, f (Δ t) = ((a.trans (d.trans a.symm)) t : X))
    (hend : Δ 1 = T (Δ 0)) :
    ∃ Γ : C(unitInterval, U), (∀ t, f (Γ t) = (d t : X)) ∧ Γ 1 = T (Γ 0) := by
  let f' := Bᶜ.restrictPreimage f
  have hf' : IsCoveringMap f' := hf.isCoveringMap_restrictPreimage
  have hTm : ∀ z : f ⁻¹' Bᶜ, T z ∈ f ⁻¹' Bᶜ := by
    intro z
    change f (T z) ∈ Bᶜ
    rw [hT]
    exact z.property
  let T' : C(↥(f ⁻¹' Bᶜ), ↥(f ⁻¹' Bᶜ)) :=
    ⟨fun z ↦ ⟨T z, hTm z⟩, (T.continuous.comp continuous_subtype_val).subtype_mk hTm⟩
  have hT' : ∀ u, f' (T' u) = f' u := fun u ↦ Subtype.ext (hT u)
  let c := a.trans (d.trans a.symm)
  have hΔm : ∀ t, Δ t ∈ f ⁻¹' Bᶜ := by
    intro t
    change f (Δ t) ∈ Bᶜ
    rw [hΔ t]
    exact (c t).property
  let Δ' : C(unitInterval, ↥(f ⁻¹' Bᶜ)) :=
    ⟨fun t ↦ ⟨Δ t, hΔm t⟩, Δ.continuous.subtype_mk hΔm⟩
  have hΔ' : f' ∘ Δ' = c := funext fun t ↦ Subtype.ext (hΔ t)
  let u : f' ⁻¹' {x} := ⟨Δ' 0, (congrFun hΔ' 0).trans c.source⟩
  have hloop : (hf'.monodromy ⟦c⟧ u : f ⁻¹' Bᶜ) = T' u :=
    (hf'.monodromy_eq_apply_one (e := u) hΔ' rfl).trans (Subtype.ext hend)
  let v := hf'.monodromy ⟦a⟧ u
  let Γ' := hf'.liftPath d v (d.source.trans v.property.symm)
  have hΓ' : f' ∘ Γ' = d := hf'.liftPath_lifts d v (d.source.trans v.property.symm)
  have hΓ0 : Γ' 0 = v := hf'.liftPath_zero d v (d.source.trans v.property.symm)
  have htransport := RiemannRochTop_monodromy_conjugated_loop f' hf' T' hT' a d u hloop
  have hΓ1 : Γ' 1 = T' v :=
    (hf'.monodromy_eq_apply_one (e := v) hΓ' hΓ0).symm.trans htransport
  refine ⟨⟨fun t ↦ (Γ' t : U), continuous_subtype_val.comp Γ'.continuous⟩,
    fun t ↦ congrArg Subtype.val (congrFun hΓ' t), ?_⟩
  exact congrArg Subtype.val (hΓ1.trans (congrArg T' hΓ0.symm))

/-- RiemannRochTop: rotation monodromy is invariant under free homotopies away from branch values. -/
lemma RiemannRochTop_rotGen_of_homotopy [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {G : Type} [Group G] [Finite G] [MulAction G C]
    (hG : ∀ k : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ k • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ))
    (hfree : ∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥)
    {Z : Type} [TopologicalSpace Z] {j g : C(Z, ↥Bᶜ)}
    (H : ContinuousMap.Homotopy j g) (x : Z) (p : Path x x)
    (Δ : C(unitInterval, C)) (k : G)
    (hΔ : ∀ t, f (Δ t) = (j (p t) : OnePoint ℂ)) (hΔend : Δ 1 = k • Δ 0)
    (q : C) (hk : b4_IsRotGen E q k)
    (Γ : C(unitInterval, C)) (l : G)
    (hΓ : ∀ t, f (Γ t) = (g (p t) : OnePoint ℂ)) (hΓend : Γ 1 = l • Γ 0) :
    ∃ q', f q' = f q ∧ b4_IsRotGen E q' l := by
  let T : C(C, C) := ⟨fun z ↦ k • z, (hG k).continuous⟩
  obtain ⟨Λ, hΛ, hΛend⟩ := RiemannRochTop_coveringOn_homotopy_lift f B
    (RiemannRochTop_galois_coveringOn hE hG f hf hgal B hfree)
    T (hgal.1 k) H x p Δ hΔ hΔend
  exact RiemannRochTop_rotGen_of_reference_lift hE hG f hf hgal B hfree
    (p.map g.continuous) (p.map g.continuous) rfl Γ Λ l k hΓ hΛ hΓend hΛend q hk

/-- RiemannRochTop: holomorphicity into a complex manifold descends through powers. -/
lemma RiemannRochTop_holomorphic_descends_power
    {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ω Y]
    (f : ℂ → Y) (n : ℕ) (hn : 0 < n) (hc : ContinuousAt f 0)
    (ha : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F) ω (fun z : ℂ ↦ f (z ^ n)) 0) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F) ω f 0 := by
  rw [contMDiffAt_iff_target]
  refine ⟨hc, ?_⟩
  apply ContDiffAt.contMDiffAt
  apply AnalyticAt.contDiffAt
  apply RiemannRochTop_analytic_descends_power _ n hn
  · exact (continuousAt_extChartAt (I := 𝓘(ℂ, F)) (f 0)).comp hc
  · have h := (contMDiffAt_iff_target.mp ha).2
    simp only [zero_pow hn.ne'] at h
    exact h.contDiffAt.analyticAt

/-- RiemannRochTop: a continuous disk quotient of a holomorphic power factor has a holomorphic germ. -/
lemma RiemannRochTop_disk_quotient_holomorphic
    {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ω Y]
    (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r)
    (g : ℂ → Y) (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F) ω g 0)
    (ψ : C(↥(Metric.closedBall (0 : ℂ) (r ^ n)), Y))
    (hψ : ∀ (z : ↥(Metric.closedBall (0 : ℂ) r))
      (w : ↥(Metric.closedBall (0 : ℂ) (r ^ n))),
      (w : ℂ) = (z : ℂ) ^ n → ψ w = g z) :
    ∃ q : ℂ → Y, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F) ω q 0 ∧
      ∀ w : ↥(Metric.closedBall (0 : ℂ) (r ^ n)), q w = ψ w := by
  let q : ℂ → Y := fun w ↦ if h : w ∈ Metric.closedBall (0 : ℂ) (r ^ n)
    then ψ ⟨w, h⟩ else g 0
  have hq : ∀ w : ↥(Metric.closedBall (0 : ℂ) (r ^ n)), q w = ψ w := by
    intro w
    simp only [q, dif_pos w.property]
  refine ⟨q, ?_, hq⟩
  apply RiemannRochTop_holomorphic_descends_power q n hn
  · have hc : ContinuousOn q (Metric.closedBall (0 : ℂ) (r ^ n)) := by
      rw [continuousOn_iff_continuous_restrict]
      have heq : (fun w : ↥(Metric.closedBall (0 : ℂ) (r ^ n)) ↦ q w) = ψ :=
        funext hq
      change Continuous (fun w : ↥(Metric.closedBall (0 : ℂ) (r ^ n)) ↦ q w)
      rw [heq]
      exact ψ.continuous
    exact hc.continuousAt (Metric.closedBall_mem_nhds _ (pow_pos hr n))
  · apply hg.congr_of_eventuallyEq
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hr] with z hz
    have hw : z ^ n ∈ Metric.closedBall (0 : ℂ) (r ^ n) := by
      have hz' : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      simpa only [Metric.mem_closedBall, dist_zero_right, norm_pow] using
        pow_le_pow_left₀ (norm_nonneg z) hz' n
    exact (hq ⟨z ^ n, hw⟩).trans (hψ ⟨z, hz⟩ ⟨z ^ n, hw⟩ rfl)

/-- RiemannRochTop: quotient maps with the same fibers have homeomorphic targets. -/
lemma RiemannRochTop_quotient_fiber_homeomorph
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(X, Z)) (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (hker : ∀ x x', f x = f x' ↔ g x = g x') :
    ∃ e : Y ≃ₜ Z, ∀ x, e (f x) = g x := by
  let a := hf.lift g (fun x x' h ↦ (hker x x').mp h)
  let b := hg.lift f (fun x x' h ↦ (hker x x').mpr h)
  have ha : ∀ x, a (f x) = g x := fun x ↦
    congrArg (fun h : C(X, Z) ↦ h x) (hf.lift_comp g (fun x x' h ↦ (hker x x').mp h))
  have hb : ∀ x, b (g x) = f x := fun x ↦
    congrArg (fun h : C(X, Y) ↦ h x) (hg.lift_comp f (fun x x' h ↦ (hker x x').mpr h))
  refine ⟨{
    toFun := a
    invFun := b
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := a.continuous
    continuous_invFun := b.continuous }, ha⟩
  · intro y
    obtain ⟨x, rfl⟩ := hf.surjective y
    rw [ha, hb]
  · intro z
    obtain ⟨x, rfl⟩ := hg.surjective z
    rw [hb, ha]

/-- RiemannRochTop: complex powers map disks onto disks of the corresponding radius. -/
lemma RiemannRochTop_power_disk_image (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    (fun z : ℂ ↦ z ^ n) '' Metric.closedBall 0 r = Metric.closedBall 0 (r ^ n) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_pow] using
      pow_le_pow_left₀ (norm_nonneg z) hz' n
  · intro hw
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w hn
    refine ⟨z, ?_, hz⟩
    have hp : ‖z‖ ^ n ≤ r ^ n := by
      rw [← norm_pow, hz]
      simpa only [Metric.mem_closedBall, dist_zero_right] using hw
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (pow_le_pow_iff_left₀ (norm_nonneg z) hr hn.ne').mp hp

/-- RiemannRochTop: a continuous map with power-map fibers gives a disk quotient homeomorphism. -/
lemma RiemannRochTop_disk_power_quotient {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r)
    (F : C(↥(Metric.closedBall (0 : ℂ) r), Y))
    (hfib : ∀ v w, F v = F w ↔ (v : ℂ) ^ n = (w : ℂ) ^ n) :
    ∃ e : ↥(Metric.closedBall (0 : ℂ) (r ^ n)) ≃ₜ ↥(Set.range F),
      ∀ (z : ↥(Metric.closedBall (0 : ℂ) r)) (w : ↥(Metric.closedBall (0 : ℂ) (r ^ n))),
        (w : ℂ) = (z : ℂ) ^ n → (e w : Y) = F z := by
  letI : CompactSpace ↥(Metric.closedBall (0 : ℂ) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) r)
  have hpow : ∀ z : ↥(Metric.closedBall (0 : ℂ) r),
      (z : ℂ) ^ n ∈ Metric.closedBall (0 : ℂ) (r ^ n) := by
    intro z
    rw [← RiemannRochTop_power_disk_image n hn r hr]
    exact ⟨z, z.property, rfl⟩
  let q : C(↥(Metric.closedBall (0 : ℂ) r), ↥(Metric.closedBall (0 : ℂ) (r ^ n))) :=
    ⟨fun z ↦ ⟨(z : ℂ) ^ n, hpow z⟩, (continuous_subtype_val.pow n).subtype_mk _⟩
  let g : C(↥(Metric.closedBall (0 : ℂ) r), ↥(Set.range F)) :=
    ⟨fun z ↦ ⟨F z, Set.mem_range_self z⟩, F.continuous.subtype_mk _⟩
  have hq : Function.Surjective q := by
    intro w
    have hw : (w : ℂ) ∈ (fun z : ℂ ↦ z ^ n) '' Metric.closedBall 0 r := by
      simpa only [RiemannRochTop_power_disk_image n hn r hr] using w.property
    obtain ⟨z, hz, heq⟩ := hw
    exact ⟨⟨z, hz⟩, Subtype.ext heq⟩
  have hg : Function.Surjective g := by
    rintro ⟨w, z, rfl⟩
    exact ⟨z, rfl⟩
  obtain ⟨e, he⟩ := RiemannRochTop_quotient_fiber_homeomorph q g
    (IsQuotientMap.of_surjective_continuous hq q.continuous)
    (IsQuotientMap.of_surjective_continuous hg g.continuous)
    (fun v w ↦ by rw [Subtype.ext_iff, Subtype.ext_iff]; exact (hfib v w).symm)
  refine ⟨e, ?_⟩
  intro z w hw
  have hw' : w = q z := Subtype.ext hw
  rw [hw']
  exact congrArg Subtype.val (he z)

/-- RiemannRochTop: a Galois map on a small coordinate disk is a power map followed by a homeomorphism. -/
lemma RiemannRochTop_local_power_model [T2Space C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    {Y : Type} [TopologicalSpace Y] [T2Space Y] (f : C → Y) (hf : Continuous f)
    (hgal : b4_IsGaloisCover G f) (x : C) (k : G) (hk : b4_IsRotGen E x k) :
    ∃ e : OpenPartialHomeomorph C ℂ, x ∈ e.source ∧ e x = 0 ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω e x ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω e.symm 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ),
        e.symm (Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) * z) = k • e.symm z) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : ℂ) r ⊆ e.target ∧
        ∃ ψ : ↥(Metric.closedBall (0 : ℂ) (r ^ orderOf k)) ≃ₜ
            ↥(Set.range (fun z : ↥(Metric.closedBall (0 : ℂ) r) ↦ f (e.symm z))),
          ∀ (z : ↥(Metric.closedBall (0 : ℂ) r))
            (w : ↥(Metric.closedBall (0 : ℂ) (r ^ orderOf k))),
            (w : ℂ) = (z : ℂ) ^ orderOf k → (ψ w : Y) = f (e.symm z) := by
  obtain ⟨e, hx, he, hehol, heinv, hrot, ε, hε, hball, hfib⟩ :=
    RiemannRochTop_local_power_fibers hE hG f hgal x k hk
  have hsmall : Metric.closedBall (0 : ℂ) (ε / 2) ⊆ Metric.ball (0 : ℂ) ε :=
    Metric.closedBall_subset_ball (half_lt_self hε)
  have htarget : Metric.closedBall (0 : ℂ) (ε / 2) ⊆ e.target := hsmall.trans hball
  have hec : Continuous (fun z : ↥(Metric.closedBall (0 : ℂ) (ε / 2)) ↦ e.symm (z : ℂ)) :=
    e.continuousOn_invFun.comp_continuous continuous_subtype_val (fun z ↦ htarget z.property)
  let F : C(↥(Metric.closedBall (0 : ℂ) (ε / 2)), Y) :=
    ⟨fun z ↦ f (e.symm z), hf.comp hec⟩
  obtain ⟨ψ, hψ⟩ := RiemannRochTop_disk_power_quotient (orderOf k) (orderOf_pos k)
    (ε / 2) (half_pos hε).le F
    (fun v w ↦ hfib v (hsmall v.property) w (hsmall w.property))
  exact ⟨e, hx, he, hehol, heinv, hrot, ε / 2, half_pos hε, htarget, ψ, hψ⟩

/-- RiemannRochTop: a quotient map whose fibers are group orbits is open. -/
lemma RiemannRochTop_galois_isOpenMap
    {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [MulAction G X]
    (f : X → Y) (hq : IsQuotientMap f) (hgal : b4_IsGaloisCover G f)
    (hG : ∀ g : G, Continuous (fun x : X ↦ g • x)) : IsOpenMap f := by
  intro U hU
  apply hq.isCoinducing.isOpen_preimage.mp
  have hpre : f ⁻¹' (f '' U) = ⋃ g : G, (fun x : X ↦ g • x) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨g, hg⟩ := hgal.2 z y hyz.symm
      apply Set.mem_iUnion.mpr
      refine ⟨g, ?_⟩
      change g • z ∈ U
      rw [hg]
      exact hy
    · intro hz
      obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hz
      exact ⟨g • z, hg, hgal.1 g z⟩
  rw [hpre]
  exact isOpen_iUnion (fun g ↦ hU.preimage (hG g))

/-- RiemannRochTop: the image of a coordinate disk under an open map is a neighborhood. -/
lemma RiemannRochTop_disk_image_mem_nhds
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X ℂ) (x : X) (hx : x ∈ e.source) (he : e x = 0)
    (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall (0 : ℂ) r ⊆ e.target)
    (f : X → Y) (hf : IsOpenMap f) :
    Set.range (fun z : ↥(Metric.closedBall (0 : ℂ) r) ↦ f (e.symm z)) ∈ 𝓝 (f x) := by
  have hopen : IsOpen (f '' (e.symm '' Metric.ball (0 : ℂ) r)) :=
    hf _ (e.isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hball))
  have hx' : x ∈ e.symm '' Metric.ball (0 : ℂ) r := by
    refine ⟨0, Metric.mem_ball_self hr, ?_⟩
    rw [← he, e.left_inv hx]
  apply Filter.mem_of_superset (hopen.mem_nhds ⟨x, hx', rfl⟩)
  rintro y ⟨u, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨⟨z, Metric.ball_subset_closedBall hz⟩, rfl⟩

/-- RiemannRochTop: a compact Galois cover has a topological power model over a branch-value neighborhood. -/
lemma RiemannRochTop_branched_disk_model [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (x : C) (k : G) (hk : b4_IsRotGen E x k) :
    ∃ e : OpenPartialHomeomorph C ℂ, x ∈ e.source ∧ e x = 0 ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω e x ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω e.symm 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ),
        e.symm (Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) * z) = k • e.symm z) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : ℂ) r ⊆ e.target ∧
        Set.range (fun z : ↥(Metric.closedBall (0 : ℂ) r) ↦ f (e.symm z)) ∈ 𝓝 (f x) ∧
        ∃ ψ : ↥(Metric.closedBall (0 : ℂ) (r ^ orderOf k)) ≃ₜ
            ↥(Set.range (fun z : ↥(Metric.closedBall (0 : ℂ) r) ↦ f (e.symm z))),
          ∀ (z : ↥(Metric.closedBall (0 : ℂ) r))
            (w : ↥(Metric.closedBall (0 : ℂ) (r ^ orderOf k))),
            (w : ℂ) = (z : ℂ) ^ orderOf k → (ψ w : OnePoint ℂ) = f (e.symm z) := by
  have hsurj : Function.Surjective f := b4cov_surjective (by simp) f hf
    (b4cov_nonconst_of_galois hE f hgal x)
  have hq : IsQuotientMap f := IsQuotientMap.of_surjective_continuous hsurj hf.continuous
  have hopen := RiemannRochTop_galois_isOpenMap f hq hgal (fun g ↦ (hG g).continuous)
  obtain ⟨e, hx, he, hehol, heinv, hrot, r, hr, hball, ψ, hψ⟩ :=
    RiemannRochTop_local_power_model hE hG f hf.continuous hgal x k hk
  exact ⟨e, hx, he, hehol, heinv, hrot, r, hr, hball,
    RiemannRochTop_disk_image_mem_nhds e x hx he r hr hball f hopen, ψ, hψ⟩

/-- RiemannRochTop: compact Galois covers factor locally through powers and injective holomorphic germs. -/
lemma RiemannRochTop_holomorphic_power_model [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (x : C) (k : G) (hk : b4_IsRotGen E x k) :
    ∃ e : OpenPartialHomeomorph C ℂ, x ∈ e.source ∧ e x = 0 ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω e x ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω e.symm 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ),
        e.symm (Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) * z) = k • e.symm z) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : ℂ) r ⊆ e.target ∧
        ∃ q : ℂ → OnePoint ℂ, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q 0 ∧
          Set.InjOn q (Metric.closedBall (0 : ℂ) (r ^ orderOf k)) ∧
          q '' Metric.closedBall (0 : ℂ) (r ^ orderOf k) ∈ 𝓝 (f x) ∧
          ∀ z ∈ Metric.closedBall (0 : ℂ) r, q (z ^ orderOf k) = f (e.symm z) := by
  obtain ⟨e, hx, he, hehol, heinv, hrot, r, hr, hball, hnhds, ψ, hψ⟩ :=
    RiemannRochTop_branched_disk_model hE hG f hf hgal x k hk
  let ψ' : C(↥(Metric.closedBall (0 : ℂ) (r ^ orderOf k)), OnePoint ℂ) :=
    ⟨fun w ↦ (ψ w : OnePoint ℂ), continuous_subtype_val.comp ψ.continuous⟩
  obtain ⟨q, hqhol, hq⟩ := RiemannRochTop_disk_quotient_holomorphic
    (orderOf k) (orderOf_pos k) r hr (fun z ↦ f (e.symm z))
    (hf.contMDiffAt.comp 0 heinv) ψ' hψ
  refine ⟨e, hx, he, hehol, heinv, hrot, r, hr, hball, q, hqhol, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have hab' : ψ ⟨a, ha⟩ = ψ ⟨b, hb⟩ := Subtype.ext (by
      change ψ' ⟨a, ha⟩ = ψ' ⟨b, hb⟩
      rw [← hq ⟨a, ha⟩, ← hq ⟨b, hb⟩]
      exact hab)
    exact congrArg Subtype.val (ψ.injective hab')
  · have himage : q '' Metric.closedBall (0 : ℂ) (r ^ orderOf k) =
        Set.range (fun z : ↥(Metric.closedBall (0 : ℂ) r) ↦ f (e.symm z)) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [hq ⟨w, hw⟩]
        exact (ψ ⟨w, hw⟩).property
      · intro hy
        obtain ⟨w, hw⟩ := ψ.surjective ⟨y, hy⟩
        refine ⟨w, w.property, ?_⟩
        rw [hq w]
        exact congrArg Subtype.val hw
    rw [himage]
    exact hnhds
  · intro z hz
    have hw : z ^ orderOf k ∈ Metric.closedBall (0 : ℂ) (r ^ orderOf k) := by
      rw [← RiemannRochTop_power_disk_image (orderOf k) (orderOf_pos k) r hr.le]
      exact ⟨z, hz, rfl⟩
    exact (hq ⟨z ^ orderOf k, hw⟩).trans (hψ ⟨z, hz⟩ ⟨z ^ orderOf k, hw⟩ rfl)

/-- RiemannRochTop: compact Galois covers have a power normal form in holomorphic coordinates. -/
lemma RiemannRochTop_biholomorphic_power_normal_form
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (x : C) (k : G) (hk : b4_IsRotGen E x k) :
    ∃ e : OpenPartialHomeomorph C ℂ, ∃ d : OpenPartialHomeomorph (OnePoint ℂ) ℂ,
      x ∈ e.source ∧ e x = 0 ∧ f x ∈ d.source ∧ d (f x) = 0 ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω e x ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω e.symm 0 ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d (f x) ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d.symm 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ),
        e.symm (Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) * z) = k • e.symm z) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), d (f (e.symm z)) = z ^ orderOf k := by
  obtain ⟨e, hx, he, hehol, heinv, hrot, r, hr, hball, q, hqhol, hqinj, _, hpower⟩ :=
    RiemannRochTop_holomorphic_power_model hE hG f hf hgal x k hk
  have hqx : q 0 = f x := by
    have h := hpower 0 (Metric.mem_closedBall_self hr.le)
    rw [zero_pow (orderOf_pos k).ne', ← he, e.left_inv hx] at h
    simpa only [he] using h
  obtain ⟨D, hD0, hD, hDq, hDhol, hDinv⟩ :=
    RiemannRochTop_injective_holomorphic_coordinates q 0 hqhol
      (Metric.closedBall 0 (r ^ orderOf k))
      (Metric.closedBall_mem_nhds _ (pow_pos hr (orderOf k))) hqinj
  have hDfx : D 0 = f x := hD.trans hqx
  have hfx : f x ∈ D.target := hDfx ▸ D.map_source hD0
  have hzero : D.symm (f x) = 0 := by rw [← hDfx, D.left_inv hD0]
  refine ⟨e, D.symm, hx, he, hfx, hzero, hehol, heinv, ?_, hDhol, hrot, ?_⟩
  · simpa only [hqx] using hDinv
  · have hp : Tendsto (fun z : ℂ ↦ z ^ orderOf k) (𝓝 0) (𝓝 0) := by
      have ht : Tendsto (fun z : ℂ ↦ z ^ orderOf k) (𝓝 0)
          (𝓝 ((0 : ℂ) ^ orderOf k)) := (continuous_pow (orderOf k)).tendsto 0
      rw [zero_pow (orderOf_pos k).ne'] at ht
      exact ht
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hr, hp.eventually hDq,
      hp.eventually (D.open_source.mem_nhds hD0)] with z hz hqz hDz
    change D.symm (f (e.symm z)) = z ^ orderOf k
    rw [← hpower z hz, ← hqz, D.left_inv hDz]

/-- RiemannRochTop: a fractional circular turn maps to one positive turn under a power map. -/
lemma RiemannRochTop_circular_arc_power (n : ℕ) (hn : 0 < n) (t : ℝ) (v : ℂ) :
    (Complex.exp (((t * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) * v) ^ n =
      Complex.exp (((t * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * v ^ n := by
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hangle : (n : ℂ) * (((t * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (((t * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hn.ne'] <;> ring
  rw [hangle]

end HodgeLean.Foundations.Program
