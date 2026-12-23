module

public import HodgeLean.Foundations.Program.RelativeFrameGateDefs
public import HodgeLean.Foundations.Program.RelativeFrameGateProofsPart1

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Manifold Filter Topology
open scoped ContDiff BoundedContinuousFunction
namespace HodgeLean.Foundations.Program
attribute [local instance] rf2_decidableProofs rf2_tangentCharted b3Forms_isManifold_real

set_option maxHeartbeats 400000 in
theorem rf2_regular_factor_equiv (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (N : Set C) (hN : IsOpen N) (a : rf2_Coeff C)
    (ha : ∀ x (z : (chartAt ℂ x).target), (chartAt ℂ x).symm z ∉ N →
      ContDiffAt ℝ ∞ (rf2_extend C a x) z ∧ a x z ≠ 0)
    (ht : ∀ x y (z : (chartAt ℂ x).target) (w : (chartAt ℂ y).target),
      (chartAt ℂ x).symm z = (chartAt ℂ y).symm w →
        a x z = a y w * deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) z) :
    ∃ e : rf2_vanishing C 0 1 N ≃ₗ[ℂ] rf2_vanishing C 1 1 N,
      ∀ θ x z, (e θ).val.val x z = a x z * θ.val.val x z := by
  have hs {p q : ℕ} (f : rf2_smoothForms C p q) (x : C) (z : (chartAt ℂ x).target) :
      ContDiffAt ℝ ∞ (rf2_extend C f.val x) z := by
    obtain ⟨g, hg, he⟩ := f.property.1 x
    apply ((hg z z.property).contDiffAt
      ((chartAt ℂ x).open_target.mem_nhds z.property)).congr_of_eventuallyEq
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds z.property] with u hu
    simp only [rf2_extend, dite_eq_left hu]
    exact he ⟨u, hu⟩
  have hzero {p q : ℕ} (f : rf2_vanishing C p q N) (x : C)
      (z : (chartAt ℂ x).target) (hz : (chartAt ℂ x).symm z ∈ N) :
      rf2_extend C f.val.val x =ᶠ[𝓝 (z : ℂ)] 0 := by
    filter_upwards [((chartAt ℂ x).isOpen_inter_preimage_symm hN).mem_nhds
      (show (z : ℂ) ∈ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' N from
        ⟨z.property, hz⟩)] with u hu
    change (if h : u ∈ (chartAt ℂ x).target then f.val.val x ⟨u, h⟩ else 0) = 0
    rw [dite_eq_left hu.1]
    exact f.property x ⟨u, hu.1⟩ hu.2
  have hm (f : rf2_vanishing C 0 1 N) :
      (fun x z ↦ a x z * f.val.val x z) ∈ rf2_smoothForms C 1 1 := by
    constructor
    · intro x
      refine ⟨fun u ↦ rf2_extend C a x u * rf2_extend C f.val.val x u, ?_, ?_⟩
      · intro u hu
        apply ContDiffAt.contDiffWithinAt
        by_cases hz : (chartAt ℂ x).symm u ∈ N
        · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          filter_upwards [hzero f x ⟨u, hu⟩ hz] with v hv
          simp only [hv, Pi.zero_apply, mul_zero]
        · exact (ha x ⟨u, hu⟩ hz).1.mul (hs f.val x ⟨u, hu⟩)
      · intro z
        simp only [rf2_extend, dite_eq_left z.property]
    · intro x y z w h
      have hf := f.val.property.2 x y z w h
      simp only [pow_zero, pow_one, mul_one] at hf ⊢
      rw [ht x y z w h, hf]
      ring
  have hd (f : rf2_vanishing C 1 1 N) :
      (fun x z ↦ f.val.val x z / a x z) ∈ rf2_smoothForms C 0 1 := by
    constructor
    · intro x
      refine ⟨fun u ↦ rf2_extend C f.val.val x u / rf2_extend C a x u, ?_, ?_⟩
      · intro u hu
        apply ContDiffAt.contDiffWithinAt
        by_cases hz : (chartAt ℂ x).symm u ∈ N
        · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          filter_upwards [hzero f x ⟨u, hu⟩ hz] with v hv
          simp only [hv, Pi.zero_apply, zero_div]
        · have hn : rf2_extend C a x u ≠ 0 := by
            simpa only [rf2_extend, dite_eq_left hu] using (ha x ⟨u, hu⟩ hz).2
          have hi : ContDiffAt ℝ ∞ (fun y : ℂ ↦ y⁻¹) (rf2_extend C a x u) :=
            (show AnalyticAt ℂ (fun y : ℂ ↦ y⁻¹) (rf2_extend C a x u) from
              analyticAt_id.inv hn).contDiffAt.restrict_scalars ℝ
          simp only [div_eq_mul_inv]
          exact (hs f.val x ⟨u, hu⟩).mul (hi.comp u (ha x ⟨u, hu⟩ hz).1)
      · intro z
        simp only [rf2_extend, dite_eq_left z.property]
    · intro x y z w h
      simp only [pow_zero, pow_one, mul_one]
      by_cases hz : (chartAt ℂ x).symm z ∈ N
      · rw [f.property x z hz, f.property y w (h ▸ hz), zero_div, zero_div, zero_mul]
      · have haw := (ha y w (by rwa [← h])).2
        have haz := (ha x z hz).2
        have ht' := ht x y z w h
        have hdne : deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) z ≠ 0 := by
          intro hh
          exact haz (ht'.trans (by rw [hh, mul_zero]))
        have hf := f.val.property.2 x y z w h
        simp only [pow_one] at hf
        rw [hf, ht']
        field_simp [haw, hdne]
  let T : rf2_vanishing C 0 1 N →ₗ[ℂ] rf2_vanishing C 1 1 N :=
    { toFun := fun f ↦ ⟨⟨fun x z ↦ a x z * f.val.val x z, hm f⟩,
        fun x z hz ↦ by change a x z * f.val.val x z = 0; rw [f.property x z hz, mul_zero]⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        apply Subtype.ext
        funext x z
        exact mul_add _ _ _
      map_smul' := by
        intro r f
        apply Subtype.ext
        apply Subtype.ext
        funext x z
        change a x z * (r * f.val.val x z) = r * (a x z * f.val.val x z)
        ring }
  let D : rf2_vanishing C 1 1 N → rf2_vanishing C 0 1 N :=
    fun f ↦ ⟨⟨fun x z ↦ f.val.val x z / a x z, hd f⟩,
      fun x z hz ↦ by change f.val.val x z / a x z = 0; rw [f.property x z hz, zero_div]⟩
  refine ⟨{ toLinearMap := T, invFun := D, left_inv := ?_, right_inv := ?_ }, fun _ _ _ ↦ rfl⟩
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    funext x z
    change a x z * f.val.val x z / a x z = f.val.val x z
    by_cases hz : (chartAt ℂ x).symm z ∈ N
    · rw [f.property x z hz, mul_zero, zero_div]
    · field_simp [(ha x z hz).2]
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    funext x z
    change a x z * (f.val.val x z / a x z) = f.val.val x z
    by_cases hz : (chartAt ℂ x).symm z ∈ N
    · rw [f.property x z hz, zero_div, mul_zero]
    · field_simp [(ha x z hz).2]

set_option maxHeartbeats 400000 in
theorem rf2_divide_by_form_aux (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C] (w : b4c_MeroForm ℂ C (Module.finrank_self ℂ))
    (hw : (w : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) w x) 0 ≠ ⊤) (N : Set C) (hN : IsOpen N)
    (hZN : Function.support (b4c_ordForm (hE := Module.finrank_self ℂ) w) ⊆ N) :
    ∃ e : rf2_vanishing C 0 1 N ≃ₗ[ℂ] rf2_vanishing C 1 1 N,
      ∀ (θ : rf2_vanishing C 0 1 N) x (z : (chartAt ℂ x).target),
        (e θ).val.val x z = rf2_meroCoeff C w x z * θ.val.val x z := by
  apply rf2_regular_factor_equiv C N hN (rf2_meroCoeff C w)
  · intro x z hz
    have ho : b4c_ordForm (hE := Module.finrank_self ℂ) w ((chartAt ℂ x).symm z) = 0 := by
      by_contra hh
      exact hz (hZN hh)
    have hr := rf2_meroCoeff_regular C w hgw x z ho
    exact ⟨hr.1.contDiffAt.restrict_scalars ℝ, hr.2⟩
  · intro x y z v h
    let θ := b4c_residue_normalizedForm (Module.finrank_self ℂ) w
    change θ ⟨(chartAt ℂ x).symm z,
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ x).symm z (1 : ℂ)⟩ =
      θ ⟨(chartAt ℂ y).symm v,
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ y).symm v (1 : ℂ)⟩ * _
    rw [rf2_inverse_chart_vector C x z (1 : ℂ), rf2_inverse_chart_vector C y v (1 : ℂ)]
    exact rf2_linear_chart_transition C θ (b4c_residue_normalizedForm_linear _ w) x y z v h

set_option maxHeartbeats 400000 in
theorem rf2_principalPart_eq_zero_iff {m : ℕ} (hm : 0 < m)
    (c h : Fin m → ℂ) (hc : c ⟨0, hm⟩ ≠ 0) :
    rf2_principalPart m c h = 0 ↔ h = 0 := by
  constructor
  · intro he
    have hz : ∀ n (hn : n < m), h ⟨n, hn⟩ = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        have hk := congrFun he ⟨n, hn⟩
        change (∑ j : Fin m, if j.val ≤ n then c ⟨n - j.val, by omega⟩ * h j else 0) = 0 at hk
        rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin m)] at hk
        · simp only [le_refl, ↓reduceIte, Nat.sub_self] at hk
          exact (mul_eq_zero.mp hk).resolve_left hc
        · intro j _ hj
          split_ifs with hjn
          · have hjlt : j.val < n := by
              have hjne : j.val ≠ n := by intro hv; apply hj; exact Fin.ext hv
              omega
            rw [ih j.val hjlt j.isLt, mul_zero]
          · rfl
        · simp
    ext k
    exact hz k.val k.isLt
  · rintro rfl
    exact map_zero _

set_option maxHeartbeats 400000 in
theorem rf2_pole_removable_iff_order (m : ℕ) (c h : ℂ → ℂ)
    (hc : AnalyticAt ℂ c 0) (hc0 : c 0 ≠ 0) (hh : AnalyticAt ℂ h 0) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      (fun z ↦ z ^ (-(m : ℤ)) * c z * h z) =ᶠ[𝓝[≠] 0] F) ↔
      (m : ℕ∞) ≤ analyticOrderAt h 0 := by
  constructor
  · rintro ⟨F, hF, he⟩
    let G : ℂ → ℂ := fun z ↦ F z / c z
    have hG : AnalyticAt ℂ G 0 := hF.div hc hc0
    have he' : h =ᶠ[𝓝[≠] 0] (fun z ↦ z ^ m * G z) := by
      filter_upwards [he, (hc.continuousAt.eventually_ne hc0).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z hz hcz hz0
      have hzn : z ≠ 0 := hz0
      dsimp [G]
      rw [← hz, zpow_neg, zpow_natCast]
      field_simp
    have he'' : h =ᶠ[𝓝 0] (fun z ↦ z ^ m * G z) :=
      (hh.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        ((analyticAt_id.pow m).mul hG).continuousAt).mp he'
    exact (natCast_le_analyticOrderAt hh).mpr
      ⟨G, hG, by simpa only [Filter.EventuallyEq, sub_zero, smul_eq_mul] using he''⟩
  · intro ho
    obtain ⟨G, hG, he⟩ := (natCast_le_analyticOrderAt hh).mp ho
    refine ⟨fun z ↦ c z * G z, hc.mul hG, ?_⟩
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
    have hzn : z ≠ 0 := hz0
    simp only [sub_zero, smul_eq_mul] at hz
    rw [hz, zpow_neg, zpow_natCast]
    field_simp

set_option maxHeartbeats 400000 in
theorem rf2_principalPart_removable_aux (m : ℕ) (hm : 0 < m) (c h : ℂ → ℂ)
    (hc : AnalyticAt ℂ c 0) (hc0 : c 0 ≠ 0) (hh : AnalyticAt ℂ h 0) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      (fun z ↦ z ^ (-(m : ℤ)) * c z * h z) =ᶠ[𝓝[≠] 0] F) ↔
      rf2_principalPart m (fun k ↦ iteratedDeriv k.val c 0 / (k.val.factorial : ℂ))
        (fun k ↦ iteratedDeriv k.val h 0 / (k.val.factorial : ℂ)) = 0 := by
  rw [rf2_pole_removable_iff_order m c h hc hc0 hh]
  rw [rf2_principalPart_eq_zero_iff hm _ _ (by simpa using hc0)]
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hh]
  constructor
  · intro hz
    ext k
    simp only [hz k.val k.isLt, zero_div, Pi.zero_apply]
  · intro hz i hi
    have he := congrFun hz ⟨i, hi⟩
    change iteratedDeriv i h 0 / (i.factorial : ℂ) = 0 at he
    exact (div_eq_zero_iff).mp he |>.resolve_right (by exact_mod_cast i.factorial_ne_zero)

set_option maxHeartbeats 400000 in
theorem rf2_exactAway_primitive_section (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (N : Set C) (p : C) :
    ∃ P : rf2_exactAway C N →ₗ[ℂ] b4c_SmoothFun ℂ C,
      (∀ θ, rf2_dbar00 C (P θ) = θ.val.val) ∧ (∀ θ, (P θ).val p = 0) := by
  let L := rf2_dbar00Linear C
  have hmem (θ : rf2_exactAway C N) : θ.val ∈ L.range := by
    have ht := θ.property.1
    change θ.val.val ∈ Submodule.span ℂ
      (rf2_dbar00 C '' (b4c_SmoothFun ℂ C : Set (C → ℂ))) at ht
    rw [← SetLike.mem_coe, rf2_dbar00_image_span C] at ht
    obtain ⟨u, hu, he⟩ := ht
    exact ⟨⟨u, hu⟩, Subtype.ext ((rf2_dbar00Linear_val C ⟨u, hu⟩).trans he)⟩
  let j : rf2_exactAway C N →ₗ[ℂ] L.range :=
    { toFun := fun θ ↦ ⟨θ.val, hmem θ⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  letI : Module.Free ℂ L.range := Module.Free.of_divisionRing ℂ L.range
  letI : Module.Projective ℂ L.range := Module.Projective.of_free
  obtain ⟨S, hS⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let D := S.comp j
  have hD (θ : rf2_exactAway C N) : L (D θ) = θ.val := by
    exact congrArg Subtype.val (LinearMap.congr_fun hS (j θ))
  let k : ℂ →ₗ[ℂ] b4c_SmoothFun ℂ C :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, contMDiff_const⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let ev : b4c_SmoothFun ℂ C →ₗ[ℂ] ℂ :=
    (LinearMap.proj p).comp (b4c_SmoothFun ℂ C).subtype
  have hk (c : ℂ) : L (k c) = 0 := by
    apply Subtype.ext
    rw [rf2_dbar00Linear_val]
    funext x z
    change wirtingerDbar (fun _ : ℂ ↦ c) (z : ℂ) = 0
    simp only [wirtingerDbar, fderiv_const_apply, map_zero, ContinuousLinearMap.zero_apply]
  let P := D - k.comp (ev.comp D)
  refine ⟨P, ?_, ?_⟩
  · intro θ
    have he : L (P θ) = θ.val := by
      change L (D θ - k (ev (D θ))) = θ.val
      rw [map_sub, hk, sub_zero, hD]
    exact (rf2_dbar00Linear_val C (P θ)).symm.trans (congrArg Subtype.val he)
  · intro θ
    change (D θ).val p - (D θ).val p = 0
    exact sub_self _

set_option maxHeartbeats 400000 in
theorem rf2_analyticOnNhd_of_wirtinger_zero (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → ℂ) (hu : ContDiffOn ℝ ∞ u U)
    (hzero : ∀ z ∈ U, wirtingerDbar u z = 0) : AnalyticOnNhd ℂ u U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hd : DifferentiableAt ℝ u z :=
    ((hu z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have ha : antiLinearPart (fderiv ℝ u z) = 0 := by
    ext v
    rw [rf2_antiLinearPart_scalar]
    change star v * wirtingerDbar u z = 0
    rw [hzero z hz, mul_zero]
  obtain ⟨L, hL⟩ := exists_restrictScalars_eq_of_antiLinearPart_eq_zero _ ha
  exact (hasFDerivAt_of_restrictScalars ℝ hd.hasFDerivAt hL).differentiableAt.differentiableWithinAt

set_option maxHeartbeats 400000 in
theorem rf2_exactAway_primitive_analytic (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (N : Set C) (hN : IsOpen N)
    (θ : rf2_exactAway C N) (u : b4c_SmoothFun ℂ C)
    (hu : rf2_dbar00 C u = θ.val.val) (x : C) :
    AnalyticOnNhd ℂ (u.val ∘ (chartAt ℂ x).symm)
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' N) := by
  apply rf2_analyticOnNhd_of_wirtinger_zero _ ((chartAt ℂ x).isOpen_inter_preimage_symm hN)
  · exact (u.property.comp_contMDiffOn
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := x))).contDiffOn.mono inter_subset_left
  · intro z hz
    have he := congrFun (congrFun hu x) ⟨z, hz.1⟩
    exact he.trans (θ.property.2 x ⟨z, hz.1⟩ hz.2)

set_option maxHeartbeats 400000 in
def rf2_normalizeLinearField (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) :
    TangentBundle 𝓘(ℂ, ℂ) C → ℂ :=
  fun v ↦ toMeromorphicNFAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) θ v.proj) 0 0 *
    (b4cov_lineEquiv (Module.finrank_self ℂ)).symm v.2

set_option maxHeartbeats 400000 in
theorem rf2_normalizeLinearField_linear (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) :
    HurwitzPrymRR_IsLinear (rf2_normalizeLinearField C θ) := by
  intro x a v w
  change _ * (b4cov_lineEquiv (Module.finrank_self ℂ)).symm (a • (v : ℂ) + (w : ℂ)) =
    a * (_ * (b4cov_lineEquiv (Module.finrank_self ℂ)).symm v) +
      _ * (b4cov_lineEquiv (Module.finrank_self ℂ)).symm w
  erw [map_add, map_smul]
  simp only [smul_eq_mul]
  ring

set_option maxHeartbeats 400000 in
theorem rf2_normalizeLinearField_eq (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ)
    (hθ : HurwitzPrymRR_IsLinear θ) (x : C)
    (hx : AnalyticAt ℂ (HurwitzPrymRR_loc (Module.finrank_self ℂ) θ x) 0)
    (v : TangentSpace 𝓘(ℂ, ℂ) x) :
    rf2_normalizeLinearField C θ ⟨x, v⟩ = θ ⟨x, v⟩ := by
  rw [rf2_normalizeLinearField, toMeromorphicNFAt_eq_self.mpr hx.meromorphicNFAt]
  rw [b4c_residue_linear_value (Module.finrank_self ℂ) θ hθ x v]
  congr 1
  dsimp only [HurwitzPrymRR_loc, b4cov_coef]
  erw [(b4cov_lineEquiv (Module.finrank_self ℂ)).map_zero, add_zero,
    (extChartAt 𝓘(ℂ, ℂ) x).left_inv (mem_extChartAt_source x), b4cov_vec_self]

set_option maxHeartbeats 400000 in
theorem rf2_normalizeLinearField_loc (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ)
    (hθ : HurwitzPrymRR_IsLinear θ) (x : C)
    (hm : MeromorphicAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) θ x) 0) :
    HurwitzPrymRR_loc (Module.finrank_self ℂ) (rf2_normalizeLinearField C θ) x =ᶠ[𝓝 0]
      toMeromorphicNFAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) θ x) 0 := by
  let hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  let L := b4cov_lineEquiv hE
  let e := extChartAt 𝓘(ℂ, ℂ) x
  have hx : x ∈ e.source := mem_extChartAt_source x
  have ht : ∀ᶠ τ : ℂ in 𝓝 0, e x + L τ ∈ e.target := by
    have hc : ContinuousAt (fun τ : ℂ ↦ e x + L τ) 0 :=
      continuousAt_const.add L.continuous.continuousAt
    apply hc.preimage_mem_nhds
    simpa only [map_zero, add_zero] using (isOpen_extChartAt_target x).mem_nhds (e.map_source hx)
  have hA : ∀ᶠ τ in 𝓝 (0 : ℂ), τ ≠ 0 → AnalyticAt ℂ (HurwitzPrymRR_loc hE θ x) τ := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_singleton_iff] using
      (hm).eventually_analyticAt
  filter_upwards [ht, hA] with τ hτ hAτ
  by_cases hzero : τ = 0
  · subst τ
    dsimp only [HurwitzPrymRR_loc, b4cov_coef]
    erw [(b4cov_lineEquiv hE).map_zero, add_zero,
      (extChartAt 𝓘(ℂ, ℂ) x).left_inv (mem_extChartAt_source x), b4cov_vec_self]
    change _ * (b4cov_lineEquiv hE).symm (b4cov_lineEquiv hE 1) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, mul_one]
  · let y := e.symm (e x + L τ)
    have hy : y ∈ e.source := e.map_target hτ
    have hcoord : L.symm (e y - e x) = τ := by
      rw [e.right_inv hτ, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
    have hlocal : AnalyticAt ℂ (HurwitzPrymRR_loc hE θ y) 0 :=
      b4c_residue_analytic_chart hE θ hθ x y hy (by
        change AnalyticAt ℂ (HurwitzPrymRR_loc hE θ x) (L.symm (e y - e x))
        rw [hcoord]
        exact hAτ hzero)
    change rf2_normalizeLinearField C θ ⟨y, b4cov_vec x y (L 1)⟩ = _
    rw [rf2_normalizeLinearField_eq C θ hθ y hlocal]
    exact (hm).eqOn_compl_singleton_toMeromorphicNFAt
      (show τ ∈ ({0} : Set ℂ)ᶜ from hzero)

set_option maxHeartbeats 400000 in
theorem rf2_linear_chart_coefficients_smooth (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ)
    (hθ : HurwitzPrymRR_IsLinear θ)
    (hc : ∀ p, ContDiffAt ℝ ∞ (HurwitzPrymRR_loc (Module.finrank_self ℂ) θ p) 0) :
    (fun x (z : (chartAt ℂ x).target) ↦ θ (b3Forms_chartVec x (1 : ℂ) z)) ∈
      rf2_smoothForms C 1 0 := by
  let a : rf2_Coeff C := fun x z ↦ θ (b3Forms_chartVec x (1 : ℂ) z)
  have hsm (x : C) (z : (chartAt ℂ x).target) : ContDiffAt ℝ ∞ (rf2_extend C a x) z := by
    let p : C := (chartAt ℂ x).symm z
    let L := b4cov_lineEquiv (Module.finrank_self ℂ)
    let H := HurwitzPrymRR_loc (Module.finrank_self ℂ) θ p
    let t : ℂ → ℂ := chartAt ℂ p ∘ (chartAt ℂ x).symm
    have ht : AnalyticAt ℂ t z :=
      rf2_chart_transition_analytic C x p z z.property (mem_chart_source ℂ p)
    have harg : ContDiffAt ℝ ∞ (fun u ↦ L.symm (t u - chartAt ℂ p p)) z :=
      (L.symm.contDiff.contDiffAt.restrict_scalars ℝ).comp (z : ℂ)
        ((ht.contDiffAt.restrict_scalars ℝ).sub contDiffAt_const)
    have harg0 : L.symm (t z - chartAt ℂ p p) = 0 := by
      change L.symm (chartAt ℂ p p - chartAt ℂ p p) = 0
      rw [sub_self, map_zero]
    have hH : ContDiffAt ℝ ∞ H (L.symm (t z - chartAt ℂ p p)) := by
      rw [harg0]
      exact hc p
    let G : ℂ → ℂ := fun u ↦ H (L.symm (t u - chartAt ℂ p p)) * L.symm 1 * deriv t u
    have hG : ContDiffAt ℝ ∞ G z :=
      ((hH.comp (z : ℂ) harg).mul contDiffAt_const).mul (ht.deriv.contDiffAt.restrict_scalars ℝ)
    apply hG.congr_of_eventuallyEq
    filter_upwards [(b3Forms_isOpen_trDom x p).mem_nhds
      (b3Forms_mem_trDom_self z.property)] with u hu
    have htu : t u ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source hu.2
    have hp : (chartAt ℂ x).symm u = (chartAt ℂ p).symm (t u) :=
      ((chartAt ℂ p).left_inv hu.2).symm
    change (if h : u ∈ (chartAt ℂ x).target then a x ⟨u, h⟩ else 0) = G u
    rw [dite_eq_left hu.1]
    change θ (b3Forms_chartVec x (1 : ℂ) u) = G u
    rw [rf2_linear_chart_transition C θ hθ x p ⟨u, hu.1⟩ ⟨t u, htu⟩ hp,
      rf2_linear_chart_coefficient C θ hθ p ⟨t u, htu⟩]
  constructor
  · intro x
    refine ⟨rf2_extend C a x, fun u hu ↦ (hsm x ⟨u, hu⟩).contDiffWithinAt, ?_⟩
    intro z
    change a x z = rf2_extend C a x z
    simp only [rf2_extend, dite_eq_left z.property]
  · intro x y z w h
    dsimp only
    simp only [pow_one, pow_zero, mul_one]
    exact rf2_linear_chart_transition C θ hθ x y z w h

set_option maxHeartbeats 400000 in
def rf2_analyticJetMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] (ℂ → ℂ)) (ha : ∀ v, AnalyticAt ℂ (f v) 0) (m : ℕ) :
    V →ₗ[ℂ] (Fin m → ℂ) where
  toFun v k := iteratedDeriv k.val (f v) 0
  map_add' := by
    intro v w
    ext k
    change iteratedDeriv k.val (f (v + w)) 0 =
      iteratedDeriv k.val (f v) 0 + iteratedDeriv k.val (f w) 0
    rw [map_add]
    exact iteratedDeriv_add (ha v).contDiffAt (ha w).contDiffAt
  map_smul' := by
    intro r v
    ext k
    change iteratedDeriv k.val (f (r • v)) 0 = r • iteratedDeriv k.val (f v) 0
    rw [map_smul]
    exact iteratedDeriv_const_smul_field r (f v)

set_option maxHeartbeats 400000 in
theorem rf2_analyticJetMap_order {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] (ℂ → ℂ)) (ha : ∀ v, AnalyticAt ℂ (f v) 0) (m : ℕ)
    (v : V) (hv : v ∈ (rf2_analyticJetMap f ha m).ker) :
    (m : ℕ∞) ≤ analyticOrderAt (f v) 0 := by
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha v)).mpr
  intro i hi
  exact congrFun (LinearMap.mem_ker.mp hv) ⟨i, hi⟩

set_option maxHeartbeats 400000 in
theorem rf2_pole_cleared_by_jet (m : ℕ) (f h : ℂ → ℂ)
    (hf : MeromorphicAt f 0) (hfo : meromorphicOrderAt f 0 = (-(m : ℤ) : ℤ))
    (hh : AnalyticAt ℂ h 0) (ho : (m : ℕ∞) ≤ analyticOrderAt h 0) :
    0 ≤ meromorphicOrderAt (fun z ↦ f z * h z) 0 := by
  change 0 ≤ meromorphicOrderAt (f * h) 0
  rw [meromorphicOrderAt_mul hf hh.meromorphicAt, hfo, hh.meromorphicOrderAt_eq]
  cases hn : analyticOrderAt h 0 with
  | top =>
    rw [ENat.map_top]
    exact le_top
  | coe n =>
    have hmn : m ≤ n := by simpa only [hn, ENat.natCast_le_natCast] using ho
    rw [ENat.map_natCast, ← WithTop.coe_add]
    exact_mod_cast (show (0 : ℤ) ≤ -(m : ℤ) + (n : ℤ) by omega)

set_option maxHeartbeats 400000 in
theorem rf2_linearField_loc_congr_on_open (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (U : Set C) (hU : IsOpen U) (p : C) (hp : p ∈ U)
    (θ η : TangentBundle 𝓘(ℂ, ℂ) C → ℂ)
    (he : ∀ q ∈ U, ∀ v : TangentSpace 𝓘(ℂ, ℂ) q, θ ⟨q, v⟩ = η ⟨q, v⟩) :
    HurwitzPrymRR_loc (Module.finrank_self ℂ) θ p =ᶠ[𝓝 0]
      HurwitzPrymRR_loc (Module.finrank_self ℂ) η p := by
  let e := chartAt ℂ p
  let L := b4cov_lineEquiv (Module.finrank_self ℂ)
  have ht0 : ContinuousAt (fun τ : ℂ ↦ e p + L τ) 0 :=
    continuousAt_const.add L.continuous.continuousAt
  have ht : Tendsto (fun τ : ℂ ↦ e p + L τ) (𝓝 0) (𝓝 (e p)) := by
    simpa only [map_zero, add_zero] using ht0.tendsto
  have hb : Tendsto (fun τ : ℂ ↦ e.symm (e p + L τ)) (𝓝 0) (𝓝 p) := by
    have h := (e.continuousAt_symm (mem_chart_target ℂ p)).tendsto.comp ht
    change Tendsto (fun τ : ℂ ↦ e.symm (e p + L τ)) (𝓝 0) (𝓝 (e.symm (e p))) at h
    rw [e.left_inv (mem_chart_source ℂ p)] at h
    exact h
  filter_upwards [hb.eventually (hU.mem_nhds hp)] with τ hτ
  change θ ⟨(extChartAt 𝓘(ℂ, ℂ) p).symm
      (extChartAt 𝓘(ℂ, ℂ) p p + L τ), _⟩ = η ⟨_, _⟩
  apply he
  change e.symm (e p + L τ) ∈ U
  exact hτ

set_option maxHeartbeats 400000 in
def rf2_repairLinearField (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (Z : Set C) (η : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) :
    TangentBundle 𝓘(ℂ, ℂ) C → ℂ :=
  fun v ↦ if v.proj ∈ Z then rf2_normalizeLinearField C η v else η v

set_option maxHeartbeats 400000 in
theorem rf2_repairLinearField_linear (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (Z : Set C) (η : TangentBundle 𝓘(ℂ, ℂ) C → ℂ)
    (hη : HurwitzPrymRR_IsLinear η) : HurwitzPrymRR_IsLinear (rf2_repairLinearField C Z η) := by
  intro p a v w
  by_cases hp : p ∈ Z
  · simp only [rf2_repairLinearField, if_pos hp]
    exact rf2_normalizeLinearField_linear C η p a v w
  · simp only [rf2_repairLinearField, if_neg hp]
    exact hη p a v w

set_option maxHeartbeats 400000 in
theorem rf2_repairLinearField_loc_on (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (Z N : Set C) (hN : IsOpen N)
    (η : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) (hη : HurwitzPrymRR_IsLinear η)
    (ha : ∀ q ∈ N, q ∉ Z → AnalyticAt ℂ (HurwitzPrymRR_loc (Module.finrank_self ℂ) η q) 0)
    (p : C) (hp : p ∈ N) :
    HurwitzPrymRR_loc (Module.finrank_self ℂ) (rf2_repairLinearField C Z η) p =ᶠ[𝓝 0]
      HurwitzPrymRR_loc (Module.finrank_self ℂ) (rf2_normalizeLinearField C η) p := by
  apply rf2_linearField_loc_congr_on_open C N hN p hp
  intro q hq v
  by_cases hqZ : q ∈ Z
  · exact if_pos hqZ
  · change (if q ∈ Z then rf2_normalizeLinearField C η ⟨q, v⟩ else η ⟨q, v⟩) = _
    rw [if_neg hqZ]
    exact (rf2_normalizeLinearField_eq C η hη q (ha q hq hqZ) v).symm

set_option maxHeartbeats 400000 in
theorem rf2_repairLinearField_smooth (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (Z N : Set C) (hZ : IsClosed Z) (hN : IsOpen N) (hZN : Z ⊆ N)
    (η : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) (hη : HurwitzPrymRR_IsLinear η)
    (hm : ∀ p ∈ N, MeromorphicAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) η p) 0)
    (ho : ∀ p ∈ N, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) η p) 0)
    (ha : ∀ p ∈ N, p ∉ Z → AnalyticAt ℂ (HurwitzPrymRR_loc (Module.finrank_self ℂ) η p) 0)
    (hs : ∀ p ∉ Z, ContDiffAt ℝ ∞ (HurwitzPrymRR_loc (Module.finrank_self ℂ) η p) 0) :
    (fun x (z : (chartAt ℂ x).target) ↦ rf2_repairLinearField C Z η (b3Forms_chartVec x (1 : ℂ) z)) ∈
      rf2_smoothForms C 1 0 := by
  apply rf2_linear_chart_coefficients_smooth C _ (rf2_repairLinearField_linear C Z η hη)
  intro p
  by_cases hp : p ∈ Z
  · have hpN := hZN hp
    have he := (rf2_repairLinearField_loc_on C Z N hN η hη ha p hpN).trans
      (rf2_normalizeLinearField_loc C η hη p (hm p hpN))
    have han := (hm p hpN).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp (ho p hpN)
    exact (han.contDiffAt.restrict_scalars ℝ).congr_of_eventuallyEq he
  · have he := rf2_linearField_loc_congr_on_open C Zᶜ hZ.isOpen_compl p hp
      (rf2_repairLinearField C Z η) η (fun q hq v ↦ if_neg hq)
    exact (hs p hp).congr_of_eventuallyEq he

set_option maxHeartbeats 400000 in
def rf2_primitiveFamily {V : Type*} [AddCommGroup V] [Module ℂ V]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C]
    (P : V →ₗ[ℂ] b4c_SmoothFun ℂ C) (p : C) : V →ₗ[ℂ] (ℂ → ℂ) where
  toFun θ τ := (P θ).val ((chartAt ℂ p).symm
    (chartAt ℂ p p + b4cov_lineEquiv (Module.finrank_self ℂ) τ))
  map_add' := by
    intro θ η
    funext τ
    exact congrArg (fun f : b4c_SmoothFun ℂ C ↦ f.val ((chartAt ℂ p).symm
      (chartAt ℂ p p + b4cov_lineEquiv (Module.finrank_self ℂ) τ))) (map_add P θ η)
  map_smul' := by
    intro a θ
    funext τ
    exact congrArg (fun f : b4c_SmoothFun ℂ C ↦ f.val ((chartAt ℂ p).symm
      (chartAt ℂ p p + b4cov_lineEquiv (Module.finrank_self ℂ) τ))) (map_smul P a θ)

set_option maxHeartbeats 400000 in
theorem rf2_primitiveFamily_analytic (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (N : Set C) (hN : IsOpen N)
    (P : rf2_exactAway C N →ₗ[ℂ] b4c_SmoothFun ℂ C)
    (hP : ∀ θ, rf2_dbar00 C (P θ) = θ.val.val) (p : C) (hp : p ∈ N)
    (θ : rf2_exactAway C N) : AnalyticAt ℂ (rf2_primitiveFamily C P p θ) 0 := by
  have ha := rf2_exactAway_primitive_analytic C N hN θ (P θ) (hP θ) p
  have hc : chartAt ℂ p p ∈ (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' N := by
    refine ⟨mem_chart_target ℂ p, ?_⟩
    change (chartAt ℂ p).symm (chartAt ℂ p p) ∈ N
    rwa [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  let L := b4cov_lineEquiv (Module.finrank_self ℂ)
  change AnalyticAt ℂ (((P θ).val ∘ (chartAt ℂ p).symm) ∘
    (fun τ : ℂ ↦ chartAt ℂ p p + L τ)) 0
  have ht : AnalyticAt ℂ (fun τ : ℂ ↦ chartAt ℂ p p + L τ) 0 :=
    analyticAt_const.add (L.toContinuousLinearMap.analyticAt (0 : ℂ))
  exact (ha (chartAt ℂ p p) hc).comp_of_eq ht (by
    change chartAt ℂ p p + L 0 = chartAt ℂ p p
    rw [map_zero, add_zero])

set_option maxHeartbeats 400000 in
theorem rf2_primitiveFamily_smooth {V : Type*} [AddCommGroup V] [Module ℂ V]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C]
    (P : V →ₗ[ℂ] b4c_SmoothFun ℂ C) (p : C) (θ : V) :
    ContDiffAt ℝ ∞ (rf2_primitiveFamily C P p θ) 0 := by
  have hg := ((P θ).property.comp_contMDiffOn
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p))).contDiffOn
  have ha := (hg (chartAt ℂ p p) (mem_chart_target ℂ p)).contDiffAt
    ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
  let L := b4cov_lineEquiv (Module.finrank_self ℂ)
  change ContDiffAt ℝ ∞ (((P θ).val ∘ (chartAt ℂ p).symm) ∘
    (fun τ : ℂ ↦ chartAt ℂ p p + L τ)) 0
  have hc : ContDiffAt ℝ ∞ (fun τ : ℂ ↦ chartAt ℂ p p + L τ) 0 :=
    contDiffAt_const.add (L.contDiff.contDiffAt.restrict_scalars ℝ)
  apply ContDiffAt.comp (x := (0 : ℂ)) _ hc
  simpa only [map_zero, add_zero] using ha

set_option maxHeartbeats 400000 in
theorem rf2_poleJetMap (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (w : b4c_MeroForm ℂ C (Module.finrank_self ℂ))
    (hgw : ∃ p, meromorphicOrderAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) w p) 0 ≠ ⊤)
    (N : Set C) (hN : IsOpen N)
    (hZN : Function.support (b4c_ordForm (hE := Module.finrank_self ℂ) w) ⊆ N) :
    ∃ (P : rf2_exactAway C N →ₗ[ℂ] b4c_SmoothFun ℂ C)
      (π : rf2_exactAway C N →ₗ[ℂ] (Fin (rf2_poleBudget C w) → ℂ)),
      (∀ θ, rf2_dbar00 C (P θ) = θ.val.val) ∧
      ∀ θ ∈ π.ker, ∀ p ∈ N,
        0 ≤ meromorphicOrderAt (fun τ ↦
          HurwitzPrymRR_loc (Module.finrank_self ℂ)
            (b4c_residue_normalizedForm (Module.finrank_self ℂ) w) p τ *
            rf2_primitiveFamily C P p θ τ) 0 := by
  obtain ⟨P, hP, _⟩ := rf2_exactAway_primitive_section C N (Classical.arbitrary C)
  let D := b4c_divForm (hE := Module.finrank_self ℂ) w
  have hfin := b4c_meroForm_orderSupport_finite (Module.finrank_self ℂ) w
  have hD (p : C) : D p = b4c_ordForm (hE := Module.finrank_self ℂ) w p :=
    RiemannRochAna_divForm_apply_of_finite (Module.finrank_self ℂ) w hfin p
  have hiN (i : D.support) : i.val ∈ N := by
    apply hZN
    change b4c_ordForm (hE := Module.finrank_self ℂ) w i.val ≠ 0
    rw [← hD]
    exact Finsupp.mem_support_iff.mp i.property
  let JType := (i : D.support) → Fin ((-D i.val).toNat) → ℂ
  let J : rf2_exactAway C N →ₗ[ℂ] JType := LinearMap.pi fun i ↦
    rf2_analyticJetMap (rf2_primitiveFamily C P i.val)
      (rf2_primitiveFamily_analytic C N hN P hP i.val (hiN i)) ((-D i.val).toNat)
  have hdim : Module.finrank ℂ JType = rf2_poleBudget C w := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_fin, Finsupp.sum]
    exact Finset.sum_attach D.support (fun p ↦ (-D p).toNat)
  let e : JType ≃ₗ[ℂ] (Fin (rf2_poleBudget C w) → ℂ) := LinearEquiv.ofFinrankEq (R := ℂ) JType (Fin (rf2_poleBudget C w) → ℂ) (by
    simpa only [Module.finrank_pi, Module.finrank_self, Fintype.card_fin, mul_one] using hdim)
  let π := e.toLinearMap.comp J
  refine ⟨P, π, hP, ?_⟩
  intro θ hθ p hp
  have ha := rf2_primitiveFamily_analytic C N hN P hP p hp θ
  let f := HurwitzPrymRR_loc (Module.finrank_self ℂ)
    (b4c_residue_normalizedForm (Module.finrank_self ℂ) w) p
  have hm : MeromorphicAt f 0 := (b4c_residue_normalizedForm_mem (Module.finrank_self ℂ) w).2 p
  have hwOrder : meromorphicOrderAt f 0 = (D p : WithTop ℤ) := by
    rw [meromorphicOrderAt_congr
      ((b4c_residue_normalizedForm_loc (Module.finrank_self ℂ) w p).filter_mono nhdsWithin_le_nhds),
      (w.property.2 p).meromorphicOrderAt_toMeromorphicNFAt]
    exact (RiemannRochAna_coe_divForm_apply (Module.finrank_self ℂ) w hfin p
      (b4c_meroForm_order_ne_top (Module.finrank_self ℂ) w hgw p)).symm
  change 0 ≤ meromorphicOrderAt (f * rf2_primitiveFamily C P p θ) 0
  by_cases hpole : D p < 0
  · have hps : p ∈ D.support := Finsupp.mem_support_iff.mpr (ne_of_lt hpole)
    let i : D.support := ⟨p, hps⟩
    have hπ : e (J θ) = 0 := LinearMap.mem_ker.mp hθ
    have hJ : J θ = 0 := e.injective (hπ.trans (map_zero e).symm)
    have hjet : θ ∈ (rf2_analyticJetMap (rf2_primitiveFamily C P p)
        (rf2_primitiveFamily_analytic C N hN P hP p hp) ((-D p).toNat)).ker := by
      exact congrFun hJ i
    have horder := rf2_analyticJetMap_order (rf2_primitiveFamily C P p)
      (rf2_primitiveFamily_analytic C N hN P hP p hp) ((-D p).toNat) θ hjet
    have hcast : -(((-D p).toNat : ℕ) : ℤ) = D p := by omega
    apply rf2_pole_cleared_by_jet ((-D p).toNat) f _ hm _ ha horder
    rw [hwOrder, hcast]
  · rw [meromorphicOrderAt_mul hm ha.meromorphicAt, hwOrder]
    exact add_nonneg (by exact_mod_cast (le_of_not_gt hpole)) ha.meromorphicOrderAt_nonneg

set_option maxHeartbeats 400000 in
theorem rf2_linear_chart_coefficient_analytic (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ)
    (hθ : HurwitzPrymRR_IsLinear θ) (x : C) (z : (chartAt ℂ x).target)
    (hc : AnalyticAt ℂ (HurwitzPrymRR_loc (Module.finrank_self ℂ) θ ((chartAt ℂ x).symm z)) 0) :
    AnalyticAt ℂ (rf2_extend C (fun y w ↦ θ (b3Forms_chartVec y (1 : ℂ) w)) x) z := by
  let p : C := (chartAt ℂ x).symm z
  let L := b4cov_lineEquiv (Module.finrank_self ℂ)
  let H := HurwitzPrymRR_loc (Module.finrank_self ℂ) θ p
  let t : ℂ → ℂ := chartAt ℂ p ∘ (chartAt ℂ x).symm
  have ht : AnalyticAt ℂ t z :=
    rf2_chart_transition_analytic C x p z z.property (mem_chart_source ℂ p)
  have harg : AnalyticAt ℂ (fun u ↦ L.symm (t u - chartAt ℂ p p)) z :=
    (L.symm.toContinuousLinearMap.analyticAt _).comp (ht.sub analyticAt_const)
  have harg0 : L.symm (t z - chartAt ℂ p p) = 0 := by
    change L.symm (chartAt ℂ p p - chartAt ℂ p p) = 0
    rw [sub_self, map_zero]
  have hH : AnalyticAt ℂ H (L.symm (t z - chartAt ℂ p p)) := by
    rw [harg0]
    exact hc
  let G : ℂ → ℂ := fun u ↦ H (L.symm (t u - chartAt ℂ p p)) * L.symm 1 * deriv t u
  have hG : AnalyticAt ℂ G z := ((hH.comp
    (f := fun u : ℂ ↦ L.symm (t u - chartAt ℂ p p)) harg).mul analyticAt_const).mul ht.deriv
  apply hG.congr
  symm
  filter_upwards [(b3Forms_isOpen_trDom x p).mem_nhds
    (b3Forms_mem_trDom_self z.property)] with u hu
  have htu : t u ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source hu.2
  have hp : (chartAt ℂ x).symm u = (chartAt ℂ p).symm (t u) :=
    ((chartAt ℂ p).left_inv hu.2).symm
  change (if h : u ∈ (chartAt ℂ x).target then θ (b3Forms_chartVec x (1 : ℂ) u) else 0) = G u
  rw [dite_eq_left hu.1, rf2_linear_chart_transition C θ hθ x p ⟨u, hu.1⟩ ⟨t u, htu⟩ hp,
    rf2_linear_chart_coefficient C θ hθ p ⟨t u, htu⟩]

set_option maxHeartbeats 400000 in
theorem rf2_linearField_chart_congr_on_open (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (U : Set C) (hU : IsOpen U)
    (θ η : TangentBundle 𝓘(ℂ, ℂ) C → ℂ)
    (he : ∀ p ∈ U, ∀ v : TangentSpace 𝓘(ℂ, ℂ) p, θ ⟨p, v⟩ = η ⟨p, v⟩)
    (x : C) (z : (chartAt ℂ x).target) (hz : (chartAt ℂ x).symm z ∈ U) :
    rf2_extend C (fun y w ↦ θ (b3Forms_chartVec y (1 : ℂ) w)) x =ᶠ[𝓝 (z : ℂ)]
      rf2_extend C (fun y w ↦ η (b3Forms_chartVec y (1 : ℂ) w)) x := by
  filter_upwards [((chartAt ℂ x).isOpen_inter_preimage_symm hU).mem_nhds
    (show (z : ℂ) ∈ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' U from
      ⟨z.property, hz⟩)] with u hu
  simp only [rf2_extend, dite_eq_left hu.1]
  exact he ((chartAt ℂ x).symm u) hu.2 ((b3Forms_chartVec x (1 : ℂ) u).2)

set_option maxHeartbeats 400000 in
theorem rf2_product_boundary_of_order (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (w : b4c_MeroForm ℂ C (Module.finrank_self ℂ))
    (hgw : ∃ p, meromorphicOrderAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) w p) 0 ≠ ⊤)
    (N : Set C) (hN : IsOpen N)
    (hZN : Function.support (b4c_ordForm (hE := Module.finrank_self ℂ) w) ⊆ N)
    (P : rf2_exactAway C N →ₗ[ℂ] b4c_SmoothFun ℂ C)
    (hP : ∀ θ, rf2_dbar00 C (P θ) = θ.val.val) (θ : rf2_exactAway C N)
    (ho : ∀ p ∈ N, 0 ≤ meromorphicOrderAt (fun τ ↦
      HurwitzPrymRR_loc (Module.finrank_self ℂ)
        (b4c_residue_normalizedForm (Module.finrank_self ℂ) w) p τ *
        rf2_primitiveFamily C P p θ τ) 0) :
    (fun x z ↦ rf2_meroCoeff C w x z * θ.val.val x z) ∈
      Submodule.span ℂ (rf2_dbar10 C '' (rf2_smoothForms C 1 0 : Set (rf2_Coeff C))) := by
  let Z := Function.support (b4c_ordForm (hE := Module.finrank_self ℂ) w)
  have hZ : IsClosed Z := (b4c_meroForm_orderSupport_finite (Module.finrank_self ℂ) w).isClosed
  let wNorm := b4c_residue_normalizedForm (Module.finrank_self ℂ) w
  let η : TangentBundle 𝓘(ℂ, ℂ) C → ℂ := fun v ↦ wNorm v * (P θ).val v.proj
  have hη : HurwitzPrymRR_IsLinear η := by
    intro p a v v'
    change wNorm ⟨p, a • v + v'⟩ * (P θ).val p =
      a * (wNorm ⟨p, v⟩ * (P θ).val p) + wNorm ⟨p, v'⟩ * (P θ).val p
    have he : wNorm ⟨p, a • v + v'⟩ = a * wNorm ⟨p, v⟩ + wNorm ⟨p, v'⟩ :=
      b4c_residue_normalizedForm_linear (Module.finrank_self ℂ) w p a v v'
    rw [he]
    ring
  have hloc (p : C) : HurwitzPrymRR_loc (Module.finrank_self ℂ) η p =
      (fun τ ↦ HurwitzPrymRR_loc (Module.finrank_self ℂ) wNorm p τ * rf2_primitiveFamily C P p θ τ) := by
    rfl
  have hm (p : C) (hp : p ∈ N) : MeromorphicAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) η p) 0 := by
    rw [hloc]
    exact ((b4c_residue_normalizedForm_mem (Module.finrank_self ℂ) w).2 p).mul
      (rf2_primitiveFamily_analytic C N hN P hP p hp θ).meromorphicAt
  have horder (p : C) (hp : p ∈ N) : 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) η p) 0 := by
    rw [hloc]
    exact ho p hp
  have hwNorm (p : C) (hp : p ∉ Z) : AnalyticAt ℂ (HurwitzPrymRR_loc (Module.finrank_self ℂ) wNorm p) 0 := by
    have hp0 : b4c_ordForm (hE := Module.finrank_self ℂ) w p = 0 := by
      simpa only [Z, Function.mem_support, not_not] using hp
    exact (rf2_normalized_unit_at C w hgw p hp0).1
  have ha (p : C) (hp : p ∈ N) (hpZ : p ∉ Z) : AnalyticAt ℂ (HurwitzPrymRR_loc (Module.finrank_self ℂ) η p) 0 := by
    rw [hloc]
    exact (hwNorm p hpZ).mul (rf2_primitiveFamily_analytic C N hN P hP p hp θ)
  have hs (p : C) (hp : p ∉ Z) : ContDiffAt ℝ ∞ (HurwitzPrymRR_loc (Module.finrank_self ℂ) η p) 0 := by
    rw [hloc]
    exact ((hwNorm p hp).contDiffAt.restrict_scalars ℝ).mul (rf2_primitiveFamily_smooth C P p θ)
  let F := rf2_repairLinearField C Z η
  have hF : HurwitzPrymRR_IsLinear F := rf2_repairLinearField_linear C Z η hη
  let v : rf2_smoothForms C 1 0 := ⟨fun x z ↦ F (b3Forms_chartVec x (1 : ℂ) z),
    rf2_repairLinearField_smooth C Z N hZ hN hZN η hη hm horder ha hs⟩
  have hd (x : C) (z : (chartAt ℂ x).target) :
      wirtingerDbar (rf2_extend C v.val x) z = rf2_meroCoeff C w x z * θ.val.val x z := by
    by_cases hp : (chartAt ℂ x).symm z ∈ N
    · have he := (rf2_repairLinearField_loc_on C Z N hN η hη ha _ hp).trans
        (rf2_normalizeLinearField_loc C η hη _ (hm _ hp))
      have hA := (hm _ hp).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp (horder _ hp)
      have hc : AnalyticAt ℂ (HurwitzPrymRR_loc (Module.finrank_self ℂ) F ((chartAt ℂ x).symm z)) 0 :=
        hA.congr he.symm
      have hg := rf2_linear_chart_coefficient_analytic C F hF x z hc
      rw [θ.property.2 x z hp, mul_zero]
      exact rf2_wirtingerDbar_hol hg.differentiableAt
    · have hpZ : (chartAt ℂ x).symm z ∉ Z := fun hz ↦ hp (hZN hz)
      have he := rf2_linearField_chart_congr_on_open C Zᶜ hZ.isOpen_compl F η
        (fun p hp v ↦ if_neg hp) x z hpZ
      have he' : rf2_extend C (fun y w ↦ η (b3Forms_chartVec y (1 : ℂ) w)) x =ᶠ[𝓝 (z : ℂ)]
          (fun t ↦ rf2_extend C (rf2_meroCoeff C w) x t * ((P θ).val ∘ (chartAt ℂ x).symm) t) := by
        filter_upwards [(chartAt ℂ x).open_target.mem_nhds z.property] with t ht
        simp only [rf2_extend, dite_eq_left ht]
        change wNorm (b3Forms_chartVec x (1 : ℂ) t) * (P θ).val ((chartAt ℂ x).symm t) =
          wNorm ⟨(chartAt ℂ x).symm t, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ x).symm t (1 : ℂ)⟩ * _
        rw [rf2_inverse_chart_vector C x ⟨t, ht⟩ (1 : ℂ)]
        rfl
      have heq := he.trans he'
      have hder := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ antiLinearPart L 1) heq.fderiv_eq
      have hp0 : b4c_ordForm (hE := Module.finrank_self ℂ) w ((chartAt ℂ x).symm z) = 0 := by
        simpa only [Z, Function.mem_support, not_not] using hpZ
      have hmc := (rf2_meroCoeff_regular C w hgw x z hp0).1
      have hu := ((P θ).property.comp_contMDiffOn
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := x))).contDiffOn
      have hud := ((hu z z.property).contDiffAt ((chartAt ℂ x).open_target.mem_nhds z.property)).differentiableAt (by simp)
      change wirtingerDbar (rf2_extend C v.val x) z = _
      rw [show wirtingerDbar (rf2_extend C v.val x) z = wirtingerDbar
        (fun t ↦ rf2_extend C (rf2_meroCoeff C w) x t * ((P θ).val ∘ (chartAt ℂ x).symm) t) z from hder]
      rw [rf2_wirtingerDbar_mul (hmc.differentiableAt.restrictScalars ℝ) hud,
        rf2_wirtingerDbar_hol hmc.differentiableAt, mul_zero, add_zero]
      rw [show wirtingerDbar ((P θ).val ∘ (chartAt ℂ x).symm) z = θ.val.val x z from
        congrFun (congrFun (hP θ) x) z]
      simp only [rf2_extend, dite_eq_left z.property]
  apply Submodule.subset_span
  refine ⟨(-v).val, (-v).property, ?_⟩
  funext x z
  have he : rf2_extend C (-v).val x = (fun t ↦ -rf2_extend C v.val x t) := by
    funext t
    change (if h : t ∈ (chartAt ℂ x).target then -v.val x ⟨t, h⟩ else 0) =
      -(if h : t ∈ (chartAt ℂ x).target then v.val x ⟨t, h⟩ else 0)
    split_ifs <;> simp only [neg_zero]
  change -antiLinearPart (fderiv ℝ (rf2_extend C (-v).val x) z) 1 = _
  rw [he, fderiv_fun_neg]
  simp only [map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  exact hd x z

set_option maxHeartbeats 400000 in
theorem rf2_principal_obstruction_aux (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C] (w : b4c_MeroForm ℂ C (Module.finrank_self ℂ))
    (hw : (w : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) w x) 0 ≠ ⊤) (N : Set C) (hN : IsOpen N)
    (hZN : Function.support (b4c_ordForm (hE := Module.finrank_self ℂ) w) ⊆ N) :
    ∃ π : rf2_exactAway C N →ₗ[ℂ] (Fin (rf2_poleBudget C w) → ℂ),
      ∀ θ ∈ π.ker,
        (fun x z ↦ rf2_meroCoeff C w x z * θ.val.val x z) ∈
          Submodule.span ℂ (rf2_dbar10 C ''
            (rf2_smoothForms C 1 0 : Set (rf2_Coeff C))) := by
  obtain ⟨P, π, hP, hπ⟩ := rf2_poleJetMap C w hgw N hN hZN
  refine ⟨π, ?_⟩
  intro θ hθ
  exact rf2_product_boundary_of_order C w hgw N hN hZN P hP θ (hπ θ hθ)

set_option maxHeartbeats 400000 in
theorem rf2_dimension_of_kernel_inclusion {V Q W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : V →ₗ[ℂ] Q) (hf : Function.Surjective f) (g : V →ₗ[ℂ] W)
    (hker : g.ker ≤ f.ker) :
    Module.Finite ℂ Q ∧ Module.finrank ℂ Q ≤ Module.finrank ℂ W := by
  letI : Module.Finite ℂ (V ⧸ g.ker) := Module.Finite.of_surjective
    g.quotKerEquivRange.symm.toLinearMap g.quotKerEquivRange.symm.surjective
  let F : (V ⧸ g.ker) →ₗ[ℂ] Q := g.ker.liftQ f hker
  have hF : Function.Surjective F := by
    intro q
    obtain ⟨v, rfl⟩ := hf q
    exact ⟨g.ker.mkQ v, rfl⟩
  refine ⟨Module.Finite.of_surjective F hF, ?_⟩
  exact (LinearMap.finrank_le_finrank_of_surjective hF).trans
    (g.quotKerEquivRange.finrank_eq.trans_le (Submodule.finrank_le g.range))

set_option maxHeartbeats 400000 in
theorem rf2_dimension_of_no_independent_family {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (n : ℕ) (h : ∀ v : Fin (n + 1) → Q, ¬ LinearIndependent ℂ v) :
    Module.Finite ℂ Q ∧ Module.finrank ℂ Q ≤ n := by
  letI : Module.Free ℂ Q := Module.Free.of_divisionRing ℂ Q
  have hr : Module.rank ℂ Q < ((n + 1 : ℕ) : Cardinal) := by
    apply lt_of_not_ge
    intro hge
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hge
    exact h v hv
  letI : Module.Finite ℂ Q := Module.rank_lt_aleph0_iff.mp
    (hr.trans Cardinal.natCast_lt_aleph0)
  refine ⟨inferInstance, ?_⟩
  by_contra hn
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
    (show n + 1 ≤ Module.finrank ℂ Q by omega)
  exact h v hv

set_option maxHeartbeats 400000 in
theorem rf2_vanishing_image_bound (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (w : b4c_MeroForm ℂ C (Module.finrank_self ℂ))
    (hw : (w : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) ≠ 0)
    (hgw : ∃ p, meromorphicOrderAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) w p) 0 ≠ ⊤)
    (N : Set C) (hN : IsOpen N)
    (hZN : Function.support (b4c_ordForm (hE := Module.finrank_self ℂ) w) ⊆ N) :
    ∃ T : rf2_vanishing C 0 1 N →ₗ[ℂ] ((rf2_smoothForms C 1 1) ⧸ rf2_boundaries C),
      Module.Finite ℂ T.range ∧
      Module.finrank ℂ T.range ≤ Module.finrank ℂ (b3_HolForm ℂ C) + rf2_poleBudget C w ∧
      ∀ τ : rf2_vanishing C 1 1 N, ∃ θ, T θ = (rf2_boundaries C).mkQ τ.val := by
  obtain ⟨e, he⟩ := rf2_divide_by_form_aux C w hw hgw N hN hZN
  obtain ⟨π, hπ⟩ := rf2_principal_obstruction_aux C w hw hgw N hN hZN
  let B := (rf2_smoothForms C 0 1) ⧸ rf2_boundaries01 C
  let E := rf2_exactAway C N
  let T := (rf2_boundaries C).mkQ.comp ((rf2_vanishing C 1 1 N).subtype.comp e.toLinearMap)
  let g := (rf2_boundaries01 C).mkQ.comp (rf2_vanishing C 0 1 N).subtype
  obtain ⟨R, hR⟩ := E.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr E.injective_subtype)
  let G := g.prod ((π.comp R).comp (rf2_vanishing C 0 1 N).subtype)
  have hker : G.ker ≤ T.rangeRestrict.ker := by
    intro θ hθ
    have hg := congrArg Prod.fst (LinearMap.mem_ker.mp hθ)
    have hj := congrArg Prod.snd (LinearMap.mem_ker.mp hθ)
    change (rf2_boundaries01 C).mkQ θ.val = 0 at hg
    have hb : θ.val ∈ rf2_boundaries01 C := (Submodule.Quotient.mk_eq_zero _).mp hg
    let ε : E := ⟨θ.val, hb, θ.property⟩
    have hr : R θ.val = ε := LinearMap.congr_fun hR ε
    change π (R θ.val) = 0 at hj
    rw [hr] at hj
    have hs := hπ ε (LinearMap.mem_ker.mpr hj)
    apply Subtype.ext
    change T θ = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (e θ).val.val ∈ Submodule.span ℂ
      (rf2_dbar10 C '' (rf2_smoothForms C 1 0 : Set (rf2_Coeff C)))
    have hval : (e θ).val.val = fun x z ↦ rf2_meroCoeff C w x z * θ.val.val x z := by
      funext x z
      exact he θ x z
    rw [hval]
    exact hs
  have hsc := b4c_dolbeault_finite (E := ℂ) (C := C) (Module.finrank_self ℂ)
  letI : Module.Finite ℂ (b4c_Dolbeault01 ℂ C) := hsc.1
  obtain ⟨eB⟩ := rf2_dolbeault01_compare_aux C
  letI : Module.Finite ℂ B := Module.Finite.of_surjective eB.symm.toLinearMap eB.symm.surjective
  have hB : Module.finrank ℂ B = Module.finrank ℂ (b3_HolForm ℂ C) := eB.finrank_eq.trans hsc.2
  have hd := rf2_dimension_of_kernel_inclusion T.rangeRestrict T.surjective_rangeRestrict G hker
  refine ⟨T, hd.1, ?_, ?_⟩
  · calc
      Module.finrank ℂ T.range ≤ Module.finrank ℂ B + rf2_poleBudget C w := by
        simpa only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
          Module.finrank_self, mul_one] using hd.2
      _ = _ := by rw [hB]
  · intro τ
    refine ⟨e.symm τ, ?_⟩
    change (rf2_boundaries C).mkQ (e (e.symm τ)).val = (rf2_boundaries C).mkQ τ.val
    rw [e.apply_symm_apply]

set_option maxHeartbeats 400000 in
theorem rf2_dbar_forms_aux (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C] (w : b4c_MeroForm ℂ C (Module.finrank_self ℂ))
    (hw : (w : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) w x) 0 ≠ ⊤) :
    Module.Finite ℂ ((rf2_smoothForms C 1 1) ⧸ rf2_boundaries C) ∧
      Module.finrank ℂ ((rf2_smoothForms C 1 1) ⧸ rf2_boundaries C) ≤
        Module.finrank ℂ (b3_HolForm ℂ C) + rf2_poleBudget C w := by
  apply rf2_dimension_of_no_independent_family (Module.finrank ℂ (b3_HolForm ℂ C) + rf2_poleBudget C w)
  intro c hc
  choose τ hτ using (fun i ↦ (rf2_boundaries C).mkQ_surjective (c i))
  let Z := (b4c_divForm (hE := Module.finrank_self ℂ) w).support
  have hlocal (i) := rf2_dbar11_localize_aux C Z (τ i)
  choose U b hU hZU hloc using hlocal
  let N : Set C := ⋂ i, U i
  have hN : IsOpen N := isOpen_iInter_of_finite hU
  have hZN : Function.support (b4c_ordForm (hE := Module.finrank_self ℂ) w) ⊆ N := by
    intro p hp
    apply mem_iInter.mpr
    intro i
    apply hZU i
    change p ∈ (b4c_divForm (hE := Module.finrank_self ℂ) w).support
    apply Finsupp.mem_support_iff.mpr
    rw [RiemannRochAna_divForm_apply_of_finite (Module.finrank_self ℂ) w
      (b4c_meroForm_orderSupport_finite (Module.finrank_self ℂ) w)]
    exact hp
  let db (i) : rf2_smoothForms C 1 1 := ⟨rf2_dbar10 C (b i).val, rf2_dbar10_smooth_aux C (b i)⟩
  let a (i) : rf2_smoothForms C 1 1 := τ i - db i
  have ha (i) : a i ∈ rf2_vanishing C 1 1 N := by
    intro x z hz
    change (τ i).val x z - rf2_dbar10 C (b i).val x z = 0
    exact hloc i x z (mem_iInter.mp hz i)
  have hdb (i) : (rf2_boundaries C).mkQ (db i) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change rf2_dbar10 C (b i).val ∈ Submodule.span ℂ
      (rf2_dbar10 C '' (rf2_smoothForms C 1 0 : Set (rf2_Coeff C)))
    exact Submodule.subset_span ⟨(b i).val, (b i).property, rfl⟩
  have hclass (i) : (rf2_boundaries C).mkQ (a i) = c i := by
    change (rf2_boundaries C).mkQ (τ i - db i) = c i
    rw [map_sub, hdb, sub_zero, hτ]
  obtain ⟨T, hTfin, hTdim, hT⟩ := rf2_vanishing_image_bound C w hw hgw N hN hZN
  have hmem (i) : c i ∈ T.range := by
    obtain ⟨θ, hθ⟩ := hT ⟨a i, ha i⟩
    exact ⟨θ, hθ.trans (hclass i)⟩
  let v := fun i ↦ (⟨c i, hmem i⟩ : T.range)
  have hli : LinearIndependent ℂ v := LinearIndependent.of_comp T.range.subtype hc
  letI : Module.Finite ℂ T.range := hTfin
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

end HodgeLean.Foundations.Program
