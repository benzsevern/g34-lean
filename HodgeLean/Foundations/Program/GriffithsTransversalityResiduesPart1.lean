module

public import HodgeLean.Foundations.Program.GriffithsTransversalityDefs
public import HodgeLean.Ported.TauCeti.TauCeti.Analysis.Contour.Residue.LogDeriv

@[expose] public section

noncomputable section
open Set Filter Topology Manifold
open scoped TensorProduct ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] Classical.propDecidable
attribute [local instance] rf8_SharedFamily.topC rf8_SharedFamily.chartC
  rf8_SharedFamily.manC rf8_SharedFamily.t2C rf8_SharedFamily.compactC
  rf8_SharedFamily.connectedC rf8_SharedFamily.actionC rf8_SharedFamily.totalChart
  rf8_SharedFamily.totalMan rf8_SharedFamily.fibreChart rf8_SharedFamily.fibreMan
  rf8_SharedFamily.fibreT2 rf8_SharedFamily.fibreCompact rf8_SharedFamily.fibreConnected
  rf8_SharedFamily.fibreFaithful

theorem b66g_vertical_comp (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a b c : b66k_Index R) (x : R.C)
    (ha : (t, x) ∈ (R.atlas.A a).source)
    (hb : (t, x) ∈ (R.atlas.A b).source)
    (hc : (t, x) ∈ (R.atlas.A c).source) :
    b66k_vertical R t a c x = b66k_vertical R t b c x * b66k_vertical R t a b x := by
  let u := R.atlas.A a (t, x)
  let w := R.atlas.A b (t, x)
  have hab : u ∈ ((R.atlas.A a).symm.trans (R.atlas.A b)).source := by
    refine ⟨(R.atlas.A a).map_source ha, ?_⟩
    change (R.atlas.A a).symm u ∈ (R.atlas.A b).source
    simpa only [u, (R.atlas.A a).left_inv ha] using hb
  have hbc : w ∈ ((R.atlas.A b).symm.trans (R.atlas.A c)).source := by
    refine ⟨(R.atlas.A b).map_source hb, ?_⟩
    change (R.atlas.A b).symm w ∈ (R.atlas.A c).source
    simpa only [w, (R.atlas.A b).left_inv hb] using hc
  have dab := (b66k_transition_analytic R a b u hab).differentiableAt
  have dbc := (b66k_transition_analytic R b c w hbc).differentiableAt
  let T : ((Fin 10 → ℂ) × ℂ) → ((Fin 10 → ℂ) × ℂ) :=
    fun v => (v.1, b66k_transition R a b v)
  have hT : T u = w := by
    apply Prod.ext
    · exact (R.atlas.hparam a _ ha).trans (R.atlas.hparam b _ hb).symm
    · exact congrArg (fun y => (R.atlas.A b y).2) ((R.atlas.A a).left_inv ha)
  have he : (fun v => b66k_transition R b c (T v)) =ᶠ[𝓝 u]
      b66k_transition R a c := by
    filter_upwards [((R.atlas.A a).symm.trans (R.atlas.A b)).open_source.mem_nhds hab]
      with v hv
    have ht : T v = R.atlas.A b ((R.atlas.A a).symm v) := by
      apply Prod.ext
      · exact (b6a_transition_fst mr_base R.C R.atlas.A R.atlas.hparam a b v hv).symm
      · rfl
    change (R.atlas.A c ((R.atlas.A b).symm (T v))).2 = _
    rw [ht]
    rw [(R.atlas.A b).left_inv (x := (R.atlas.A a).symm v) hv.2]
    rfl
  have dbc' : HasFDerivAt (b66k_transition R b c)
      (fderiv ℂ (b66k_transition R b c) w) (T u) := by
    rw [hT]
    exact dbc.hasFDerivAt
  have hder := dbc'.comp u (hasFDerivAt_fst.prodMk dab.hasFDerivAt)
  have hf := (hder.congr_of_eventuallyEq he.symm).fderiv
  have hl (L : ((Fin 10 → ℂ) × ℂ) →L[ℂ] ℂ) (q : ℂ) :
      L (0, q) = q * L (0, 1) := by
    have hp : ((0 : Fin 10 → ℂ), q) = q • ((0 : Fin 10 → ℂ), (1 : ℂ)) := by
      simp
    rw [hp, map_smul]
    rfl
  simp only [b66k_vertical]
  change fderiv ℂ (b66k_transition R a c) u (0, 1) = _
  rw [hf]
  change fderiv ℂ (b66k_transition R b c) w
    (0, fderiv ℂ (b66k_transition R a b) u (0, 1)) = _
  rw [hl, mul_comm]

theorem b66g_overlap_eventually (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a b : b66k_Index R) (z : ℂ) (hz : z ∈ b66k_refinementDomain R t 1 a b) :
    ∀ᶠ w in 𝓝 z,
      (t, ((R.atlas.A a).symm (t.val, w)).2) ∈ (R.atlas.A a).source ∩ (R.atlas.A b).source ∧
      R.atlas.A a (t, ((R.atlas.A a).symm (t.val, w)).2) = (t.val, w) ∧
      (R.atlas.A b (t, ((R.atlas.A a).symm (t.val, w)).2)).2 =
        b66k_transition R a b (t.val, w) := by
  have hi := b66k_inverse_slice R t a z hz.1
  have hm : (t.val, z) ∈ ((R.atlas.A a).symm.trans (R.atlas.A b)).source := by
    refine ⟨hz.1, ?_⟩
    change (R.atlas.A a).symm (t.val, z) ∈ (R.atlas.A b).source
    simpa only [one_smul, hi] using hz.2
  have hopen := ((R.atlas.A a).symm.trans (R.atlas.A b)).open_source
  have hev := (continuous_const.prodMk continuous_id).continuousAt
    (hopen.mem_nhds hm)
  filter_upwards [hev] with w hw
  change (t.val, w) ∈ (R.atlas.A a).target ∧
    (R.atlas.A a).symm (t.val, w) ∈ (R.atlas.A b).source at hw
  have hiw := b66k_inverse_slice R t a w hw.1
  rw [hiw]
  exact ⟨⟨(R.atlas.A a).map_target hw.1, hw.2⟩, (R.atlas.A a).right_inv hw.1, rfl⟩

theorem b66g_transition_mem (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a b : b66k_Index R) (z : ℂ) (hz : z ∈ b66k_refinementDomain R t 1 a b) :
    (t.val, z) ∈ ((R.atlas.A a).symm.trans (R.atlas.A b)).source ∧
    b66k_transition R a b (t.val, z) ∈ b66k_domain R t b ∧
    AnalyticAt ℂ (fun w => b66k_transition R a b (t.val, w)) z ∧
    AnalyticAt ℂ (fun w => fderiv ℂ (b66k_transition R a b) (t.val, w) (0, 1)) z := by
  have hi := b66k_inverse_slice R t a z hz.1
  have hm : (t.val, z) ∈ ((R.atlas.A a).symm.trans (R.atlas.A b)).source := by
    refine ⟨hz.1, ?_⟩
    change (R.atlas.A a).symm (t.val, z) ∈ (R.atlas.A b).source
    simpa only [one_smul, hi] using hz.2
  have hd : ContDiffAt ℂ ω (b66k_transition R a b) (t.val, z) :=
    (b66k_transition_analytic R a b _ hm).contDiffAt
  have hd' : ContDiffAt ℂ ω
      (fun u => fderiv ℂ (b66k_transition R a b) u (0, 1)) (t.val, z) :=
    (hd.fderiv_right (by simp)).clm_apply contDiffAt_const
  refine ⟨hm, ?_, ?_, ?_⟩
  · have hy : (R.atlas.A a).symm (t.val, z) ∈ (R.atlas.A b).source := hm.2
    change (t.val, (R.atlas.A b ((R.atlas.A a).symm (t.val, z))).2) ∈ (R.atlas.A b).target
    have h1 : (R.atlas.A b ((R.atlas.A a).symm (t.val, z))).1 = t.val := by
      rw [R.atlas.hparam b _ hy, b66k_inverse_parameter R a _ hz.1]
    convert (R.atlas.A b).map_source hy using 1
    exact Prod.ext h1.symm rfl
  · exact (b66k_transition_analytic R a b _ hm).comp
      (analyticAt_const.prod analyticAt_id)
  · exact (hd'.comp z (contDiffAt_const.prodMk contDiffAt_id)).analyticAt

theorem b66g_boundaries_aux (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) :
    b66k_boundaries R t ≤
      b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t) ∧
    b66g_scalarBoundaries R t ≤ b66g_scalarCycles R t := by
  constructor
  · refine Submodule.span_le.mpr ?_
    rintro c ⟨v, hv, rfl⟩
    constructor
    · apply Submodule.subset_span
      refine ⟨?_, ?_⟩
      · intro a b z hz
        obtain ⟨_, hdom, han, hvert⟩ := b66g_transition_mem R t a b z hz
        have h1 : AnalyticAt ℂ (fun w =>
            fderiv ℂ (b66k_transition R a b) (t.val, w) (0, 1) * v a w -
              v b (b66k_transition R a b (t.val, w))) z :=
          (hvert.mul (hv a z hz.1)).sub (AnalyticAt.comp (f := fun w =>
            b66k_transition R a b (t.val, w)) (hv b _ hdom) han)
        apply h1.congr
        filter_upwards [b66g_overlap_eventually R t a b z hz] with w ⟨hmem, ha, hb⟩
        simp only [b66k_boundary, ite_eq_left hmem, b66k_vertical, ha, hb]
      · intro a b x hx
        simp only [b66k_boundary, ite_eq_right hx]
    · change b66k_differential R t (b66k_boundary R t v) = 0
      funext a b c x
      simp only [b66k_differential, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with hx
      · simp only [b66k_boundary, ite_eq_left (show (t, x) ∈ (R.atlas.A a).source ∩
            (R.atlas.A c).source from ⟨hx.1.1, hx.2⟩),
          ite_eq_left (show (t, x) ∈ (R.atlas.A b).source ∩
            (R.atlas.A c).source from ⟨hx.1.2, hx.2⟩), ite_eq_left hx.1,
          b66g_vertical_comp R t a b c x hx.1.1 hx.1.2 hx.2]
        ring
      · rfl
  · refine Submodule.span_le.mpr ?_
    rintro c ⟨v, hv, rfl⟩
    apply Submodule.subset_span
    refine ⟨?_, ?_, ?_⟩
    · intro a b z hz
      obtain ⟨_, hdom, han, _⟩ := b66g_transition_mem R t a b z hz
      have h1 : AnalyticAt ℂ (fun w =>
          v a w - v b (b66k_transition R a b (t.val, w))) z :=
        (hv a z hz.1).sub (AnalyticAt.comp (f := fun w =>
          b66k_transition R a b (t.val, w)) (hv b _ hdom) han)
      apply h1.congr
      filter_upwards [b66g_overlap_eventually R t a b z hz] with w ⟨hmem, ha, hb⟩
      simp only [b66g_scalarBoundary, ite_eq_left hmem, ha, hb]
    · intro a b x hx
      simp only [b66g_scalarBoundary, ite_eq_right hx]
    · intro a b c x ha hb hc
      simp only [b66g_scalarBoundary, ite_eq_left (show (t, x) ∈ (R.atlas.A a).source ∩
          (R.atlas.A c).source from ⟨ha, hc⟩),
        ite_eq_left (show (t, x) ∈ (R.atlas.A b).source ∩
          (R.atlas.A c).source from ⟨hb, hc⟩),
        ite_eq_left (show (t, x) ∈ (R.atlas.A a).source ∩
          (R.atlas.A b).source from ⟨ha, hb⟩)]
      ring

theorem b66g_slice_value (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) (y : rf8_fibre R.C t) (hy : y.val ∈ (R.atlas.A a).source) :
    R.atlas.A a y.val = (t.val, (R.atlas.A a y.val).2) := by
  refine Prod.ext ?_ rfl
  rw [R.atlas.hparam a _ hy]
  exact congrArg Subtype.val y.property

theorem b66g_slice_coordinate_aux (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun p : rf8_fibre R.C t => (R.atlas.A a p.val).2)
      {p | p.val ∈ (R.atlas.A a).source} ∧
    ∀ p : rf8_fibre R.C t, p.val ∈ (R.atlas.A a).source →
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
        (fun y : rf8_fibre R.C t => (R.atlas.A a y.val).2) p ≠ 0 := by
  set F : rf8_fibre R.C t → ℂ := fun y => (R.atlas.A a y.val).2
  have hchart : ContMDiffOn 𝓘(ℂ, (Fin 10 → ℂ) × ℂ) 𝓘(ℂ, (Fin 10 → ℂ) × ℂ) ω
      (R.atlas.A a) (R.atlas.A a).source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (R.atlas.hA a).2)
  have hsnd : ContMDiff 𝓘(ℂ, (Fin 10 → ℂ) × ℂ) 𝓘(ℂ, ℂ) ω
      (Prod.snd : (Fin 10 → ℂ) × ℂ → ℂ) := contDiff_snd.contMDiff
  have hF : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F {p | p.val ∈ (R.atlas.A a).source} :=
    hsnd.comp_contMDiffOn (hchart.comp (R.hincl t).contMDiffOn (fun p hp => hp))
  refine ⟨hF, fun p hp hzero => ?_⟩
  have hopen : IsOpen {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A a).source} :=
    (R.atlas.A a).open_source.preimage continuous_subtype_val
  have hFp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F p := hF.contMDiffAt (hopen.mem_nhds hp)
  let e := extChartAt 𝓘(ℂ, ℂ) p
  let g : ℂ → ℂ := F ∘ e.symm
  have hg : AnalyticAt ℂ g (e p) := by
    have h := (contMDiffAt_iff.mp hFp).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
      modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
    exact h.analyticAt
  have hU : e.target ∩ e.symm ⁻¹' {y | y.val ∈ (R.atlas.A a).source} ∈ 𝓝 (e p) := by
    refine inter_mem (extChartAt_target_mem_nhds p) ?_
    apply (continuousAt_extChartAt_symm p).preimage_mem_nhds
    rw [extChartAt_to_inv p]
    exact hopen.mem_nhds hp
  have hinj : InjOn g (e.target ∩ e.symm ⁻¹' {y | y.val ∈ (R.atlas.A a).source}) := by
    intro w₁ hw₁ w₂ hw₂ hw
    have h1 := b66g_slice_value R t a (e.symm w₁) hw₁.2
    have h2 := b66g_slice_value R t a (e.symm w₂) hw₂.2
    have hv : (e.symm w₁).val = (e.symm w₂).val := by
      apply (R.atlas.A a).injOn hw₁.2 hw₂.2
      rw [h1, h2]
      exact congrArg (fun z => (t.val, z)) hw
    have hy : e.symm w₁ = e.symm w₂ := Subtype.ext hv
    rw [← e.right_inv hw₁.1, ← e.right_inv hw₂.1, hy]
  apply rf8_deriv_ne_zero_of_injOn hU hg hinj
  have hm := (hFp.mdifferentiableAt (by simp)).mfderiv_abuse
  rw [hzero] at hm
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, modelWithCornersSelf_coe, range_id, fderivWithin_univ] at hm
  change fderiv ℂ (F ∘ (extChartAt 𝓘(ℂ, ℂ) p).symm) (extChartAt 𝓘(ℂ, ℂ) p p) 1 = 0
  rw [← hm]
  rfl

theorem b66g_forms_spec (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (m : ℕ)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) :
    (∀ a, AnalyticOnNhd ℂ (fun z => q a ((R.atlas.A a).symm (t.val, z)).2)
      (b66k_domain R t a)) ∧
    (∀ a b x, (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      q a x = b66k_vertical R t a b x ^ m * q b x) ∧
    ∀ a x, (t, x) ∉ (R.atlas.A a).source → q a x = 0 := by
  induction hq using Submodule.span_induction with
  | mem q hq => exact hq
  | zero =>
    refine ⟨fun a z _ => analyticAt_const, fun _ _ _ _ _ => by simp, fun _ _ _ => rfl⟩
  | add q r _ _ hq hr =>
    refine ⟨fun a => (hq.1 a).add (hr.1 a), fun a b x ha hb => ?_, fun a x hx => ?_⟩
    · simp only [Pi.add_apply]
      rw [hq.2.1 a b x ha hb, hr.2.1 a b x ha hb]
      ring
    · simp only [Pi.add_apply]
      rw [hq.2.2 a x hx, hr.2.2 a x hx, add_zero]
  | smul k q _ hq =>
    refine ⟨fun a => ?_, fun a b x ha hb => ?_, fun a x hx => ?_⟩
    · exact (hq.1 a).const_smul (c := k)
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hq.2.1 a b x ha hb]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hq.2.2 a x hx, mul_zero]

theorem b66g_holomorphic_spec (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {u : b66k_Cochain R} (hu : u ∈ b66k_holomorphicCochains R t) :
    (∀ a b, AnalyticOnNhd ℂ
      (fun z => u a b ((R.atlas.A a).symm (t.val, z)).2)
      (b66k_refinementDomain R t 1 a b)) ∧
    ∀ a b x, (t, x) ∉ (R.atlas.A a).source ∩ (R.atlas.A b).source → u a b x = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu => exact hu
  | zero => exact ⟨fun a b z _ => analyticAt_const, fun _ _ _ _ => rfl⟩
  | add u w _ _ hu hw =>
    refine ⟨fun a b => (hu.1 a b).add (hw.1 a b), fun a b x hx => ?_⟩
    simp only [Pi.add_apply]
    rw [hu.2 a b x hx, hw.2 a b x hx, add_zero]
  | smul k u _ hu =>
    refine ⟨fun a b => ?_, fun a b x hx => ?_⟩
    · exact (hu.1 a b).const_smul (c := k)
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hu.2 a b x hx, mul_zero]

theorem b66g_kernel_spec (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {u : b66k_Cochain R} (hu : u ∈ LinearMap.ker (b66k_differential R t))
    (a b c : b66k_Index R) (x : R.C) (ha : (t, x) ∈ (R.atlas.A a).source)
    (hb : (t, x) ∈ (R.atlas.A b).source) (hc : (t, x) ∈ (R.atlas.A c).source) :
    u a c x = u b c x + b66k_vertical R t b c x * u a b x := by
  have h := congrFun (congrFun (congrFun (congrFun (LinearMap.mem_ker.mp hu) a) b) c) x
  simp only [b66k_differential, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
    ite_eq_left (show (t, x) ∈ (R.atlas.A a).source ∩ (R.atlas.A b).source ∩
      (R.atlas.A c).source from ⟨⟨ha, hb⟩, hc⟩)] at h
  linear_combination h

theorem b66g_chart_slice (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (b : b66k_Index R) (x : R.C) (hb : (t, x) ∈ (R.atlas.A b).source) :
    R.atlas.A b (t, x) = (t.val, (R.atlas.A b (t, x)).2) ∧
    ((R.atlas.A b).symm (t.val, (R.atlas.A b (t, x)).2)).2 = x := by
  have h1 : R.atlas.A b (t, x) = (t.val, (R.atlas.A b (t, x)).2) :=
    Prod.ext (R.atlas.hparam b _ hb) rfl
  refine ⟨h1, ?_⟩
  rw [← h1, (R.atlas.A b).left_inv hb]

theorem b66g_target_coefficient (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (q : b66g_Coeff R) (a b : b66k_Index R) (z : ℂ)
    (hz : z ∈ b66k_refinementDomain R t 1 a b)
    (hq : AnalyticOnNhd ℂ (fun z => q b ((R.atlas.A b).symm (t.val, z)).2)
      (b66k_domain R t b)) :
    AnalyticAt ℂ (fun w => q b ((R.atlas.A a).symm (t.val, w)).2) z := by
  obtain ⟨_, hdom, han, _⟩ := b66g_transition_mem R t a b z hz
  have h1 : AnalyticAt ℂ (fun w =>
      q b ((R.atlas.A b).symm (t.val, b66k_transition R a b (t.val, w))).2) z :=
    AnalyticAt.comp (f := fun w => b66k_transition R a b (t.val, w)) (hq _ hdom) han
  apply h1.congr
  filter_upwards [b66g_overlap_eventually R t a b z hz] with w ⟨hmem, _, hb⟩
  rw [← hb, (b66g_chart_slice R t b _ hmem.2).2]

theorem b66g_contract_mem (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 1) {u : b66k_Cochain R}
    (hu : u ∈ b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t)) :
    b66g_contract R q u ∈ b66g_scalarCycles R t := by
  obtain ⟨hqa, hql, _⟩ := b66g_forms_spec R t 1 hq
  obtain ⟨hua, huz⟩ := b66g_holomorphic_spec R t hu.1
  apply Submodule.subset_span
  refine ⟨fun a b z hz => ?_, fun a b x hx => ?_, fun a b c x ha hb hc => ?_⟩
  · exact (b66g_target_coefficient R t q a b z hz (hqa b)).mul (hua a b z hz)
  · simp only [b66g_contract, huz a b x hx, mul_zero]
  · simp only [b66g_contract]
    rw [b66g_kernel_spec R t hu.2 a b c x ha hb hc, hql b c x hb hc, pow_one]
    ring

theorem b66g_contract_boundary (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 1) {u : b66k_Cochain R}
    (hu : u ∈ b66k_boundaries R t) :
    b66g_contract R q u ∈ b66g_scalarBoundaries R t := by
  obtain ⟨hqa, hql, _⟩ := b66g_forms_spec R t 1 hq
  obtain ⟨v, hv, rfl⟩ := b66k_boundary_representation R t u hu
  apply Submodule.subset_span
  refine ⟨fun a z => q a ((R.atlas.A a).symm (t.val, z)).2 * v a z,
    fun a => (hqa a).mul (hv a), ?_⟩
  funext a b x
  simp only [b66g_contract, b66k_boundary, b66g_scalarBoundary]
  split_ifs with hx
  · rw [(b66g_chart_slice R t a x hx.1).2, (b66g_chart_slice R t b x hx.2).2,
      hql a b x hx.1 hx.2, pow_one]
    ring
  · exact mul_zero _

theorem b66g_cup_aux (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) :
    (∃ C : b66k_cechH1 R t →ₗ[ℂ] (b66g_forms R t 1 →ₗ[ℂ] b66g_H1O R t),
      ∀ (u : b66k_Cochain R)
      (_hu : u ∈ b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t))
      (c : b66k_cechH1 R t) (_hc : c.val = (b66k_boundaries R t).mkQ u)
      (q : b66g_forms R t 1),
      (C c q).val = (b66g_scalarBoundaries R t).mkQ (b66g_contract R q.val u)) ∧
    ∀ q r : b66g_forms R t 1, b66g_product R q.val r.val ∈ b66g_forms R t 2 := by
  constructor
  · let Z := b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t)
    let Φ : Z →ₗ[ℂ] (b66g_forms R t 1 →ₗ[ℂ] b66g_H1O R t) :=
      LinearMap.mk₂ ℂ (fun (u : Z) (q : b66g_forms R t 1) =>
        (⟨(b66g_scalarBoundaries R t).mkQ (b66g_contract R q.val u.val),
          Submodule.mem_map_of_mem (b66g_contract_mem R t q.property u.property)⟩ :
            b66g_H1O R t))
        (fun u w q => by
          apply Subtype.ext
          change (b66g_scalarBoundaries R t).mkQ (b66g_contract R q.val (u.val + w.val)) =
            (b66g_scalarBoundaries R t).mkQ _ + (b66g_scalarBoundaries R t).mkQ _
          rw [← map_add]
          congr 1
          funext a b x
          simp only [b66g_contract, Pi.add_apply]
          ring)
        (fun k u q => by
          apply Subtype.ext
          change (b66g_scalarBoundaries R t).mkQ (b66g_contract R q.val (k • u.val)) =
            k • (b66g_scalarBoundaries R t).mkQ _
          rw [← map_smul]
          congr 1
          funext a b x
          simp only [b66g_contract, Pi.smul_apply, smul_eq_mul]
          ring)
        (fun u q r => by
          apply Subtype.ext
          change (b66g_scalarBoundaries R t).mkQ (b66g_contract R (q.val + r.val) u.val) =
            (b66g_scalarBoundaries R t).mkQ _ + (b66g_scalarBoundaries R t).mkQ _
          rw [← map_add]
          congr 1
          funext a b x
          simp only [b66g_contract, Pi.add_apply]
          ring)
        (fun k u q => by
          apply Subtype.ext
          change (b66g_scalarBoundaries R t).mkQ (b66g_contract R (k • q.val) u.val) =
            k • (b66g_scalarBoundaries R t).mkQ _
          rw [← map_smul]
          congr 1
          funext a b x
          simp only [b66g_contract, Pi.smul_apply, smul_eq_mul]
          ring)
    let f : Z →ₗ[ℂ] b66k_Quotient R t := (b66k_boundaries R t).mkQ ∘ₗ Z.subtype
    have hker : LinearMap.ker f ≤ LinearMap.ker Φ := by
      intro u hu
      have hb : u.val ∈ b66k_boundaries R t :=
        (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hu)
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro q
      apply Subtype.ext
      exact (Submodule.Quotient.mk_eq_zero _).mpr (b66g_contract_boundary R t q.property hb)
    have hrange : LinearMap.range f = b66k_cechH1 R t := by
      simp only [f, LinearMap.range_comp, Submodule.range_subtype]
      rfl
    refine ⟨(LinearMap.ker f).liftQ Φ hker ∘ₗ f.quotKerEquivRange.symm.toLinearMap ∘ₗ
      (LinearEquiv.ofEq _ _ hrange.symm).toLinearMap, ?_⟩
    intro u hu c hc q
    have he : f.quotKerEquivRange.symm (LinearEquiv.ofEq _ _ hrange.symm c) =
        (LinearMap.ker f).mkQ ⟨u, hu⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      apply Subtype.ext
      simp only [LinearEquiv.coe_ofEq_apply, Submodule.mkQ_apply,
        LinearMap.quotKerEquivRange_apply_mk]
      exact hc
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, he,
      Submodule.liftQ_apply, Submodule.mkQ_apply]
    rfl
  · intro q r
    obtain ⟨hqa, hql, hqz⟩ := b66g_forms_spec R t 1 q.property
    obtain ⟨hra, hrl, hrz⟩ := b66g_forms_spec R t 1 r.property
    apply Submodule.subset_span
    refine ⟨fun a => (hqa a).mul (hra a), fun a b x ha hb => ?_, fun a x hx => ?_⟩
    · simp only [b66g_product]
      rw [hql a b x ha hb, hrl a b x ha hb]
      ring
    · simp only [b66g_product, hqz a x hx, zero_mul]


/-- Fibre coordinate of a retained chart. -/
def b66g_slice (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (a : b66k_Index R) :
    rf8_fibre R.C t → ℂ := fun y => (R.atlas.A a y.val).2

/-- Derivative of the fibre coordinate of a retained chart. -/
def b66g_sliceD (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (a : b66k_Index R)
    (p : rf8_fibre R.C t) : ℂ →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (b66g_slice R t a) p

/-- Derivative of a fibre chart. -/
def b66g_chartD (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (x₀ y : rf8_fibre R.C t) :
    ℂ →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extChartAt 𝓘(ℂ, ℂ) x₀) y

theorem b66g_clm_apply (L : ℂ →L[ℂ] ℂ) (v : ℂ) : L v = v * L 1 := by
  have : v = v • (1 : ℂ) := by simp
  conv_lhs => rw [this]
  rw [map_smul, smul_eq_mul]

theorem b66g_fibre_val (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (y : rf8_fibre R.C t) : y.val = (t, y.val.2) :=
  Prod.ext y.property rfl

theorem b66g_slice_contMDiffAt (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) (y : rf8_fibre R.C t) (hy : y.val ∈ (R.atlas.A a).source) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b66g_slice R t a) y :=
  (b66g_slice_coordinate_aux R t a).1.contMDiffAt
    (((R.atlas.A a).open_source.preimage continuous_subtype_val).mem_nhds hy)

theorem b66g_slice_chart (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) (x₀ y : rf8_fibre R.C t)
    (hy : y ∈ (extChartAt 𝓘(ℂ, ℂ) x₀).source) (hya : y.val ∈ (R.atlas.A a).source) :
    AnalyticAt ℂ (b66g_slice R t a ∘ (extChartAt 𝓘(ℂ, ℂ) x₀).symm)
      (extChartAt 𝓘(ℂ, ℂ) x₀ y) ∧
    deriv (b66g_slice R t a ∘ (extChartAt 𝓘(ℂ, ℂ) x₀).symm)
      (extChartAt 𝓘(ℂ, ℂ) x₀ y) ≠ 0 ∧
    ∀ v : ℂ, b66g_sliceD R t a y v =
      deriv (b66g_slice R t a ∘ (extChartAt 𝓘(ℂ, ℂ) x₀).symm)
        (extChartAt 𝓘(ℂ, ℂ) x₀ y) * b66g_chartD R t x₀ y v := by
  set e := extChartAt 𝓘(ℂ, ℂ) x₀
  set h := b66g_slice R t a ∘ e.symm
  have hyt : e y ∈ e.target := e.map_source hy
  have hinv : e.symm (e y) = y := e.left_inv hy
  have hopen : IsOpen {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A a).source} :=
    (R.atlas.A a).open_source.preimage continuous_subtype_val
  have hsym : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (e y) :=
    (contMDiffOn_extChartAt_symm x₀ (e y) hyt).contMDiffAt
      (extChartAt_target_mem_nhds' hyt)
  have hsl : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b66g_slice R t a) (e.symm (e y)) := by
    rw [hinv]
    exact b66g_slice_contMDiffAt R t a y hya
  have hh : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h (e y) := hsl.comp (e y) hsym
  have han : AnalyticAt ℂ h (e y) := (contMDiffAt_iff_contDiffAt.mp hh).analyticAt
  have hU : e.target ∩ e.symm ⁻¹' {y | y.val ∈ (R.atlas.A a).source} ∈ 𝓝 (e y) := by
    refine inter_mem (extChartAt_target_mem_nhds' hyt) ?_
    apply (continuousAt_extChartAt_symm'' hyt).preimage_mem_nhds
    rw [hinv]
    exact hopen.mem_nhds hya
  have hinj : InjOn h (e.target ∩ e.symm ⁻¹' {y | y.val ∈ (R.atlas.A a).source}) := by
    intro w₁ hw₁ w₂ hw₂ hw
    have h1 := b66g_slice_value R t a (e.symm w₁) hw₁.2
    have h2 := b66g_slice_value R t a (e.symm w₂) hw₂.2
    have hv : (e.symm w₁).val = (e.symm w₂).val := by
      apply (R.atlas.A a).injOn hw₁.2 hw₂.2
      rw [h1, h2]
      exact congrArg (fun z => (t.val, z)) hw
    have hy' : e.symm w₁ = e.symm w₂ := Subtype.ext hv
    rw [← e.right_inv hw₁.1, ← e.right_inv hw₂.1, hy']
  refine ⟨han, rf8_deriv_ne_zero_of_injOn hU han hinj, fun v => ?_⟩
  have heq : b66g_slice R t a =ᶠ[𝓝 y] h ∘ e := by
    filter_upwards [extChartAt_source_mem_nhds' hy] with y' hy'
    simp only [h, Function.comp_apply, e.left_inv hy']
  have hmd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h (e y) :=
    mdifferentiableAt_iff_differentiableAt.mpr han.differentiableAt
  have hme : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e y :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℂ, ℂ)])
  have hH : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (b66g_slice R t a) y
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv h (e y))).comp
        (b66g_chartD R t x₀ y)) :=
    (HasMFDerivAt.comp (g := h) (f := e) y
      han.differentiableAt.hasDerivAt.hasFDerivAt.hasMFDerivAt
      hme.hasMFDerivAt).congr_of_eventuallyEq_abuse heq
  unfold b66g_sliceD
  rw [hH.mfderiv]
  exact mul_comm (b66g_chartD R t x₀ y v) _

theorem b66g_transition_hasDerivAt (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a b : b66k_Index R) (z : ℂ)
    (hz : (t.val, z) ∈ ((R.atlas.A a).symm.trans (R.atlas.A b)).source) :
    HasDerivAt (fun w => b66k_transition R a b (t.val, w))
      (fderiv ℂ (b66k_transition R a b) (t.val, z) (0, 1)) z := by
  have hd := (b66k_transition_analytic R a b _ hz).differentiableAt.hasFDerivAt
  have hi : HasDerivAt (fun w : ℂ => ((t.val, w) : (Fin 10 → ℂ) × ℂ)) (0, 1) z :=
    (hasDerivAt_const z t.val).prodMk (hasDerivAt_id z)
  exact hd.comp_hasDerivAt z hi

theorem b66g_slice_change (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a b : b66k_Index R) (p : rf8_fibre R.C t)
    (ha : p.val ∈ (R.atlas.A a).source) (hb : p.val ∈ (R.atlas.A b).source) (v : ℂ) :
    b66g_sliceD R t b p v = b66k_vertical R t a b p.val.2 * b66g_sliceD R t a p v := by
  set g : ℂ → ℂ := fun w => b66k_transition R a b (t.val, w)
  have hpa := b66g_slice_value R t a p ha
  have hz : (t.val, b66g_slice R t a p) ∈ ((R.atlas.A a).symm.trans (R.atlas.A b)).source := by
    refine ⟨?_, ?_⟩
    · change (t.val, (R.atlas.A a p.val).2) ∈ (R.atlas.A a).target
      rw [← hpa]
      exact (R.atlas.A a).map_source ha
    · change (R.atlas.A a).symm (t.val, (R.atlas.A a p.val).2) ∈ (R.atlas.A b).source
      rw [← hpa, (R.atlas.A a).left_inv ha]
      exact hb
  have hg := b66g_transition_hasDerivAt R t a b _ hz
  have hopen : IsOpen {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A a).source} :=
    (R.atlas.A a).open_source.preimage continuous_subtype_val
  have heq : b66g_slice R t b =ᶠ[𝓝 p] g ∘ b66g_slice R t a := by
    filter_upwards [hopen.mem_nhds ha] with y hy
    change (R.atlas.A b y.val).2 =
      (R.atlas.A b ((R.atlas.A a).symm (t.val, (R.atlas.A a y.val).2))).2
    rw [← b66g_slice_value R t a y hy, (R.atlas.A a).left_inv hy]
  have hmg : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g (b66g_slice R t a p) :=
    mdifferentiableAt_iff_differentiableAt.mpr hg.differentiableAt
  have hma : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (b66g_slice R t a) p :=
    (b66g_slice_contMDiffAt R t a p ha).mdifferentiableAt (by simp)
  have hH : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (b66g_slice R t b) p
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (fderiv ℂ (b66k_transition R a b) (t.val, b66g_slice R t a p) (0, 1))).comp
        (b66g_sliceD R t a p)) :=
    (HasMFDerivAt.comp (g := g) (f := b66g_slice R t a) p hg.hasFDerivAt.hasMFDerivAt
      hma.hasMFDerivAt).congr_of_eventuallyEq_abuse heq
  unfold b66g_sliceD at hH ⊢
  rw [hH.mfderiv]
  have hv : fderiv ℂ (b66k_transition R a b) (t.val, b66g_slice R t a p) (0, 1) =
      b66k_vertical R t a b p.val.2 := by
    change _ = fderiv ℂ (b66k_transition R a b) (R.atlas.A a (t, p.val.2)) (0, 1)
    rw [← b66g_fibre_val R t p]
    exact congrArg (fun u => fderiv ℂ (b66k_transition R a b) u (0, 1)) hpa.symm
  rw [← hv]
  exact mul_comm (b66g_sliceD R t a p v) _

theorem b66g_slice_ne (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) (p : rf8_fibre R.C t) (ha : p.val ∈ (R.atlas.A a).source) :
    b66g_sliceD R t a p 1 ≠ 0 := by
  intro h0
  apply (b66g_slice_coordinate_aux R t a).2 p ha
  apply ContinuousLinearMap.ext
  intro (v : ℂ)
  have hz : b66g_sliceD R t a p = 0 :=
    ContinuousLinearMap.ext_ring (by rw [h0]; rfl)
  exact congrArg (fun L : ℂ →L[ℂ] ℂ => L v) hz

/-- The differential on the fibre with given retained chart coefficients. -/
def b66g_toForm (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) :
    b66g_Coeff R →ₗ[ℂ] (TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ) where
  toFun q P := q P.proj.val P.proj.val.2 * b66g_sliceD R t P.proj.val P.proj P.2
  map_add' q r := by
    funext P
    simp only [Pi.add_apply]
    ring
  map_smul' c q := by
    funext P
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Retained chart coefficients of a differential on the fibre. -/
def b66g_ofForm (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (θ : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ) : b66g_Coeff R := fun a x =>
  if (t, x) ∈ (R.atlas.A a).source then
    θ ⟨(⟨(t, x), rfl⟩ : rf8_fibre R.C t),
      ((b66g_sliceD R t a ⟨(t, x), rfl⟩ 1)⁻¹ : ℂ)⟩ else 0

theorem b66g_lin_smul' {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {θ : TangentBundle 𝓘(ℂ, ℂ) X → ℂ}
    (hlin : ∀ (x : X) (a : ℂ) (v w : TangentSpace 𝓘(ℂ, ℂ) x),
      θ ⟨x, a • v + w⟩ = a * θ ⟨x, v⟩ + θ ⟨x, w⟩) (x : X) (c : ℂ)
    (w : TangentSpace 𝓘(ℂ, ℂ) x) :
    θ ⟨x, c • w⟩ = c * θ ⟨x, w⟩ := by
  have h0 : θ ⟨x, (0 : TangentSpace 𝓘(ℂ, ℂ) x)⟩ = 0 := by
    have := hlin x 1 0 0
    simp only [one_smul, add_zero, one_mul] at this
    linear_combination -this
  have := hlin x c w 0
  rw [h0, add_zero, add_zero] at this
  exact this

theorem b66g_lin_smul {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {θ : TangentBundle 𝓘(ℂ, ℂ) X → ℂ}
    (hlin : ∀ (x : X) (a : ℂ) (v w : TangentSpace 𝓘(ℂ, ℂ) x),
      θ ⟨x, a • v + w⟩ = a * θ ⟨x, v⟩ + θ ⟨x, w⟩) (x : X) (c w : ℂ) :
    θ ⟨x, c * w⟩ = c * θ ⟨x, w⟩ :=
  b66g_lin_smul' hlin x c w

theorem b66g_fibre_mk (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (p : rf8_fibre R.C t) : (⟨(t, p.val.2), rfl⟩ : rf8_fibre R.C t) = p :=
  Subtype.ext (b66g_fibre_val R t p).symm

theorem b66g_mem_source (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) (p : rf8_fibre R.C t) :
    p.val ∈ (R.atlas.A a).source ↔ (t, p.val.2) ∈ (R.atlas.A a).source := by
  rw [← b66g_fibre_val R t p]

theorem b66g_toForm_apply (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 1) (a : b66k_Index R)
    (p : rf8_fibre R.C t) (ha : p.val ∈ (R.atlas.A a).source) (v : ℂ) :
    b66g_toForm R t q ⟨p, v⟩ = q a p.val.2 * b66g_sliceD R t a p v := by
  obtain ⟨_, hql, _⟩ := b66g_forms_spec R t 1 hq
  have hb : p.val ∈ (R.atlas.A p.val).source := (R.atlas.hA p.val).1
  have hlaw := hql a p.val p.val.2 ((b66g_mem_source R t a p).mp ha)
    ((b66g_mem_source R t p.val p).mp hb)
  change q p.val p.val.2 * b66g_sliceD R t p.val p v = _
  rw [b66g_slice_change R t a p.val p ha hb v, hlaw, pow_one]
  ring

theorem b66g_form_chart (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {θ : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ}
    (hlin : ∀ (x : rf8_fibre R.C t) (a : ℂ) (v w : TangentSpace 𝓘(ℂ, ℂ) x),
      θ ⟨x, a • v + w⟩ = a * θ ⟨x, v⟩ + θ ⟨x, w⟩) (x₀ y : rf8_fibre R.C t)
    (hy : y ∈ (extChartAt 𝓘(ℂ, ℂ) x₀).source) (v : ℂ) :
    θ ⟨y, v⟩ = b66g_chartD R t x₀ y v * b4cov_coef θ x₀ 1 (extChartAt 𝓘(ℂ, ℂ) x₀ y) := by
  have h1 : b4cov_vec x₀ y (b66g_chartD R t x₀ y v) = v :=
    (congrArg (b4cov_vec x₀ y) (b4cov_triv_eq_mfderiv x₀ y hy v).symm).trans
      (b4cov_vec_triv x₀ y hy v)
  have h2 : b4cov_vec x₀ y (b66g_chartD R t x₀ y v) =
      b66g_chartD R t x₀ y v • b4cov_vec x₀ y (1 : ℂ) := by
    rw [← b4cov_vec_smul x₀ y hy, smul_eq_mul, mul_one]
  have h3 : b4cov_coef θ x₀ 1 (extChartAt 𝓘(ℂ, ℂ) x₀ y) = θ ⟨y, b4cov_vec x₀ y (1 : ℂ)⟩ := by
    rw [b4cov_coef, (extChartAt 𝓘(ℂ, ℂ) x₀).left_inv hy]
  rw [h3]
  refine Eq.trans ?_ (b66g_lin_smul' hlin y _ _)
  rw [← h2, h1]

theorem b66g_chartD_vec (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (x₀ y : rf8_fibre R.C t) (hy : y ∈ (extChartAt 𝓘(ℂ, ℂ) x₀).source) (u : ℂ) :
    b66g_chartD R t x₀ y (b4cov_vec x₀ y u) = u :=
  (b4cov_triv_eq_mfderiv x₀ y hy (b4cov_vec x₀ y u)).symm.trans (b4cov_triv_vec x₀ y hy u)

theorem b66g_toForm_lin (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (q : b66g_Coeff R) (x : rf8_fibre R.C t) (c v w : ℂ) :
    b66g_toForm R t q ⟨x, c * v + w⟩ =
      c * b66g_toForm R t q ⟨x, v⟩ + b66g_toForm R t q ⟨x, w⟩ := by
  change q x.val x.val.2 * b66g_sliceD R t x.val x (c * v + w) =
    c * (q x.val x.val.2 * b66g_sliceD R t x.val x v) +
      q x.val x.val.2 * b66g_sliceD R t x.val x w
  rw [b66g_clm_apply (b66g_sliceD R t x.val x) (c * v + w),
    b66g_clm_apply (b66g_sliceD R t x.val x) v, b66g_clm_apply (b66g_sliceD R t x.val x) w]
  ring

theorem b66g_toForm_mem (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 1) :
    b66g_toForm R t q ∈ b3_HolForm ℂ (rf8_fibre R.C t) := by
  obtain ⟨hqa, _, _⟩ := b66g_forms_spec R t 1 hq
  have hF : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  apply b4cov_mem_holForm_of_coef hF
  · intro x c v w
    exact b66g_toForm_lin R t q x c v w
  · intro x₀
    set e := extChartAt 𝓘(ℂ, ℂ) x₀
    set a := x₀.val
    set u : ℂ := b4cov_lineEquiv hF 1
    set h := b66g_slice R t a ∘ e.symm
    have hx₀ : x₀.val ∈ (R.atlas.A a).source := (R.atlas.hA a).1
    obtain ⟨han, _, _⟩ := b66g_slice_chart R t a x₀ x₀ (mem_extChartAt_source x₀) hx₀
    have hopen : IsOpen {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A a).source} :=
      (R.atlas.A a).open_source.preimage continuous_subtype_val
    have hex : e x₀ ∈ e.target := e.map_source (mem_extChartAt_source x₀)
    have hU : e.target ∩ e.symm ⁻¹' {y | y.val ∈ (R.atlas.A a).source} ∈ 𝓝 (e x₀) := by
      refine inter_mem (extChartAt_target_mem_nhds' hex) ?_
      apply (continuousAt_extChartAt_symm'' hex).preimage_mem_nhds
      rw [e.left_inv (mem_extChartAt_source x₀)]
      exact hopen.mem_nhds hx₀
    have hval : h (e x₀) = b66g_slice R t a x₀ := by
      simp only [h, Function.comp_apply, e.left_inv (mem_extChartAt_source x₀)]
    have hdom : h (e x₀) ∈ b66k_domain R t a := by
      rw [hval]
      change (t.val, (R.atlas.A a x₀.val).2) ∈ (R.atlas.A a).target
      rw [← b66g_slice_value R t a x₀ hx₀]
      exact (R.atlas.A a).map_source hx₀
    have hQ : AnalyticAt ℂ (fun z => q a ((R.atlas.A a).symm (t.val, z)).2) (h (e x₀)) :=
      hqa a _ hdom
    have hR : AnalyticAt ℂ (fun s => q a ((R.atlas.A a).symm (t.val, h s)).2 *
        (deriv h s * u)) (e x₀) :=
      (AnalyticAt.comp (f := h) hQ han).mul (han.deriv.mul analyticAt_const)
    apply hR.congr
    filter_upwards [hU] with s hs
    have hy : e.symm s ∈ e.source := e.map_target hs.1
    obtain ⟨_, _, hD⟩ := b66g_slice_chart R t a x₀ (e.symm s) hy hs.2
    change q a ((R.atlas.A a).symm (t.val, h s)).2 * (deriv h s * u) =
      q (e.symm s).val (e.symm s).val.2 *
        b66g_sliceD R t (e.symm s).val (e.symm s) (b4cov_vec x₀ (e.symm s) u)
    have hpt : ((R.atlas.A a).symm (t.val, h s)).2 = (e.symm s).val.2 := by
      change ((R.atlas.A a).symm (t.val, (R.atlas.A a (e.symm s).val).2)).2 = _
      rw [← b66g_slice_value R t a _ hs.2, (R.atlas.A a).left_inv hs.2]
    have k1 : b66g_sliceD R t a (e.symm s) (b4cov_vec x₀ (e.symm s) u) = deriv h s * u := by
      refine (hD _).trans ?_
      rw [b66g_chartD_vec R t x₀ _ hy, e.right_inv hs.1]
    have hap := b66g_toForm_apply R t hq a (e.symm s) hs.2 (b4cov_vec x₀ (e.symm s) u)
    refine Eq.trans ?_ hap.symm
    rw [k1, hpt]

theorem b66g_form_one {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {θ : TangentBundle 𝓘(ℂ, ℂ) X → ℂ}
    (hlin : ∀ (x : X) (a : ℂ) (v w : TangentSpace 𝓘(ℂ, ℂ) x),
      θ ⟨x, a • v + w⟩ = a * θ ⟨x, v⟩ + θ ⟨x, w⟩) (x : X) (w : ℂ) :
    θ ⟨x, w⟩ = w * θ ⟨x, (1 : ℂ)⟩ := by
  have h := b66g_lin_smul hlin x w 1
  rw [mul_one] at h
  exact h

theorem b66g_toForm_ofForm (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {θ : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ}
    (hlin : ∀ (x : rf8_fibre R.C t) (a : ℂ) (v w : TangentSpace 𝓘(ℂ, ℂ) x),
      θ ⟨x, a • v + w⟩ = a * θ ⟨x, v⟩ + θ ⟨x, w⟩) :
    b66g_toForm R t (b66g_ofForm R t θ) = θ := by
  funext P
  obtain ⟨p, v⟩ := P
  have hb : p.val ∈ (R.atlas.A p.val).source := (R.atlas.hA p.val).1
  have hsrc := (b66g_mem_source R t p.val p).mp hb
  change b66g_ofForm R t θ p.val p.val.2 * b66g_sliceD R t p.val p v = θ ⟨p, v⟩
  suffices hw : ∀ w : ℂ, b66g_ofForm R t θ p.val p.val.2 * b66g_sliceD R t p.val p w =
      θ ⟨p, w⟩ from hw v
  intro v
  unfold b66g_ofForm
  rw [ite_eq_left hsrc, b66g_fibre_mk R t p]
  have hne := b66g_slice_ne R t p.val p hb
  rw [b66g_form_one hlin p, b66g_form_one hlin p v, b66g_clm_apply (b66g_sliceD R t p.val p) v]
  field_simp

theorem b66g_ofForm_toForm (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 1) :
    b66g_ofForm R t (b66g_toForm R t q) = q := by
  obtain ⟨_, _, hqz⟩ := b66g_forms_spec R t 1 hq
  funext a x
  unfold b66g_ofForm
  split_ifs with h
  · have hap := b66g_toForm_apply R t hq a ⟨(t, x), rfl⟩ h
      ((b66g_sliceD R t a ⟨(t, x), rfl⟩ 1)⁻¹)
    refine hap.trans ?_
    have hne := b66g_slice_ne R t a ⟨(t, x), rfl⟩ h
    rw [b66g_clm_apply (b66g_sliceD R t a ⟨(t, x), rfl⟩)]
    change q a x * (_ * _) = q a x
    field_simp
  · exact (hqz a x h).symm

theorem b66g_ofForm_mem (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {θ : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ}
    (hθ : θ ∈ b3_HolForm ℂ (rf8_fibre R.C t)) :
    b66g_ofForm R t θ ∈ b66g_forms R t 1 := by
  have hlin := hθ.2
  apply Submodule.subset_span
  refine ⟨fun a z₀ hz₀ => ?_, fun a b x ha hb => ?_, fun a x hx => ?_⟩
  · let y₀ : rf8_fibre R.C t :=
      ⟨(R.atlas.A a).symm (t.val, z₀), Subtype.ext (b66k_inverse_parameter R a _ hz₀)⟩
    have hy₀a : y₀.val ∈ (R.atlas.A a).source := (R.atlas.A a).map_target hz₀
    set e := extChartAt 𝓘(ℂ, ℂ) y₀
    set h := b66g_slice R t a ∘ e.symm
    obtain ⟨han, hder, _⟩ :=
      b66g_slice_chart R t a y₀ y₀ (mem_extChartAt_source y₀) hy₀a
    have hz : h (e y₀) = z₀ := by
      change (R.atlas.A a (e.symm (e y₀)).val).2 = z₀
      rw [e.left_inv (mem_extChartAt_source y₀)]
      change (R.atlas.A a ((R.atlas.A a).symm (t.val, z₀))).2 = z₀
      rw [(R.atlas.A a).right_inv hz₀]
    rw [← hz]
    refine (analyticAt_comp_iff_of_deriv_ne_zero han hder).mp ?_
    have hex : e y₀ ∈ e.target := e.map_source (mem_extChartAt_source y₀)
    have hopen : IsOpen {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A a).source} :=
      (R.atlas.A a).open_source.preimage continuous_subtype_val
    have hU : e.target ∩ e.symm ⁻¹' {y | y.val ∈ (R.atlas.A a).source} ∈ 𝓝 (e y₀) := by
      refine inter_mem (extChartAt_target_mem_nhds' hex) ?_
      apply (continuousAt_extChartAt_symm'' hex).preimage_mem_nhds
      rw [e.left_inv (mem_extChartAt_source y₀)]
      exact hopen.mem_nhds hy₀a
    have hK : AnalyticAt ℂ (fun s => b4cov_coef θ y₀ 1 s / deriv h s) (e y₀) :=
      (b4cov_coef_analyticAt θ hθ.1 y₀ 1 _ hex).div han.deriv hder
    apply hK.congr
    filter_upwards [hU] with s hs
    have hy : e.symm s ∈ e.source := e.map_target hs.1
    obtain ⟨_, _, hD⟩ := b66g_slice_chart R t a y₀ (e.symm s) hy hs.2
    have hpt : ((R.atlas.A a).symm (t.val, h s)).2 = (e.symm s).val.2 := by
      change ((R.atlas.A a).symm (t.val, (R.atlas.A a (e.symm s).val).2)).2 = _
      rw [← b66g_slice_value R t a _ hs.2, (R.atlas.A a).left_inv hs.2]
    change _ = b66g_ofForm R t θ a ((R.atlas.A a).symm (t.val, h s)).2
    rw [hpt]
    unfold b66g_ofForm
    rw [ite_eq_left ((b66g_mem_source R t a _).mp hs.2), b66g_fibre_mk R t (e.symm s)]
    have hne := b66g_slice_ne R t a (e.symm s) hs.2
    have h1 := hD 1
    rw [e.right_inv hs.1] at h1
    rw [b66g_form_chart R t hlin y₀ (e.symm s) hy, e.right_inv hs.1,
      b66g_clm_apply (b66g_chartD R t y₀ (e.symm s)), h1]
    rw [h1] at hne
    have hc : b66g_chartD R t y₀ (e.symm s) 1 ≠ 0 := right_ne_zero_of_mul hne
    field_simp
    rfl
  · unfold b66g_ofForm
    rw [ite_eq_left ha, ite_eq_left hb, pow_one]
    have hch := b66g_slice_change R t a b ⟨(t, x), rfl⟩ ha hb 1
    have hna := b66g_slice_ne R t a ⟨(t, x), rfl⟩ ha
    have hnb := b66g_slice_ne R t b ⟨(t, x), rfl⟩ hb
    have e1 : (b66g_sliceD R t a ⟨(t, x), rfl⟩ 1)⁻¹ =
        b66k_vertical R t a b x * (b66g_sliceD R t b ⟨(t, x), rfl⟩ 1)⁻¹ := by
      rw [hch] at hnb ⊢
      have hv : b66k_vertical R t a b x ≠ 0 := left_ne_zero_of_mul hnb
      field_simp
    rw [e1]
    exact b66g_lin_smul hlin _ _ _
  · unfold b66g_ofForm
    rw [ite_eq_right hx]

theorem b66g_pullback_apply (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (q : b66g_Coeff R) (g : b4b_Group) (a : b66k_Index R)
    (p : rf8_fibre R.C t) (ha : p.val ∈ (R.atlas.A a).source) (v : ℂ) :
    b3_pullback ℂ ℂ (fun x : rf8_fibre R.C t => g • x) (b66g_toForm R t q) ⟨p, v⟩ =
      b66g_pull R t 1 g q a p.val.2 * b66g_sliceD R t a p v := by
  set c : b66k_Index R := (g • p).val
  set D := b66k_deckCoordinate R t g a c
  have hc : (g • p).val ∈ (R.atlas.A c).source := (R.atlas.hA c).1
  have hpa := b66g_slice_value R t a p ha
  have hsym : (R.atlas.A a).symm (t.val, b66g_slice R t a p) = p.val := by
    change (R.atlas.A a).symm (t.val, (R.atlas.A a p.val).2) = p.val
    rw [← hpa, (R.atlas.A a).left_inv ha]
  have hz : b66g_slice R t a p ∈ b66k_refinementDomain R t g a c := by
    refine ⟨?_, ?_⟩
    · change (t.val, (R.atlas.A a p.val).2) ∈ (R.atlas.A a).target
      rw [← hpa]
      exact (R.atlas.A a).map_source ha
    · rw [hsym]
      exact hc
  have hD : HasDerivAt D (deriv D (b66g_slice R t a p)) (b66g_slice R t a p) :=
    (b66k_deckCoordinate_analytic R t g a c _ hz).differentiableAt.hasDerivAt
  have hopen : IsOpen {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A a).source} :=
    (R.atlas.A a).open_source.preimage continuous_subtype_val
  have heq : b66g_slice R t c ∘ (fun x : rf8_fibre R.C t => g • x) =ᶠ[𝓝 p]
      D ∘ b66g_slice R t a := by
    filter_upwards [hopen.mem_nhds ha] with y hy
    change (R.atlas.A c (t, g • y.val.2)).2 =
      (R.atlas.A c (t, g • ((R.atlas.A a).symm (t.val, (R.atlas.A a y.val).2)).2)).2
    rw [← b66g_slice_value R t a y hy, (R.atlas.A a).left_inv hy]
  have hma : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (b66g_slice R t a) p :=
    (b66g_slice_contMDiffAt R t a p ha).mdifferentiableAt (by simp)
  have hmc : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (b66g_slice R t c) (g • p) :=
    (b66g_slice_contMDiffAt R t c (g • p) hc).mdifferentiableAt (by simp)
  have hmg : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : rf8_fibre R.C t => g • x) p :=
    ((R.hG t g) p).mdifferentiableAt (by simp)
  have hmD : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) D (b66g_slice R t a p) :=
    mdifferentiableAt_iff_differentiableAt.mpr hD.differentiableAt
  have hH : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (b66g_slice R t c ∘ (fun x : rf8_fibre R.C t => g • x)) p
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv D (b66g_slice R t a p))).comp
        (b66g_sliceD R t a p)) :=
    (HasMFDerivAt.comp (g := D) (f := b66g_slice R t a) p hD.hasFDerivAt.hasMFDerivAt
      hma.hasMFDerivAt).congr_of_eventuallyEq_abuse heq
  have hchain := mfderiv_comp_apply p hmc hmg v
  rw [hH.mfderiv] at hchain
  have hsrc : (t, p.val.2) ∈ (R.atlas.A a).source := (b66g_mem_source R t a p).mp ha
  have hval : (R.atlas.A a (t, p.val.2)).2 = b66g_slice R t a p := by
    change _ = (R.atlas.A a p.val).2
    rw [← b66g_fibre_val R t p]
  change q (g • p).val (g • p).val.2 *
      b66g_sliceD R t c (g • p) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : rf8_fibre R.C t => g • x) p v) =
    (if (t, p.val.2) ∈ (R.atlas.A a).source then q (t, g • p.val.2) (g • p.val.2) *
      deriv (b66k_deckCoordinate R t g a (t, g • p.val.2)) (R.atlas.A a (t, p.val.2)).2 ^ 1
      else 0) * b66g_sliceD R t a p v
  rw [ite_eq_left hsrc, pow_one, hval]
  have k : b66g_sliceD R t c (g • p)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : rf8_fibre R.C t => g • x) p v) =
      deriv D (b66g_slice R t a p) * b66g_sliceD R t a p v :=
    hchain.symm.trans (mul_comm (b66g_sliceD R t a p v) _)
  refine (congrArg (fun w => q (g • p).val (g • p).val.2 * w) k).trans ?_
  change q c (g • p.val.2) * (deriv D (b66g_slice R t a p) * b66g_sliceD R t a p v) =
    q c (g • p.val.2) * deriv D (b66g_slice R t a p) * b66g_sliceD R t a p v
  ring

theorem b66g_projector_apply (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (q : b66g_Coeff R) (a : b66k_Index R) (x : R.C) :
    b66g_projector R t q a x =
      ∑ g : b4b_Group, (b4b_projectorCoeff g : ℂ) * b66g_pull R t 1 g q a x := by
  unfold b66g_projector
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  rfl

theorem b66g_projector_form (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 1) :
    (∑ g : b4b_Group, (b4b_projectorCoeff g : ℂ) •
      b3_pullback ℂ ℂ (fun x : rf8_fibre R.C t => g • x) (b66g_toForm R t q)) ∈
        b3_HolForm ℂ (rf8_fibre R.C t) ∧
    b66g_ofForm R t (∑ g : b4b_Group, (b4b_projectorCoeff g : ℂ) •
      b3_pullback ℂ ℂ (fun x : rf8_fibre R.C t => g • x) (b66g_toForm R t q)) =
        b66g_projector R t q := by
  have hmem : (∑ g : b4b_Group, (b4b_projectorCoeff g : ℂ) •
      b3_pullback ℂ ℂ (fun x : rf8_fibre R.C t => g • x) (b66g_toForm R t q)) ∈
        b3_HolForm ℂ (rf8_fibre R.C t) :=
    Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _
      (b3_pullback_mem_holForm _ (R.hG t g) _ (b66g_toForm_mem R t hq))
  refine ⟨hmem, ?_⟩
  funext a x
  rw [b66g_projector_apply]
  unfold b66g_ofForm
  split_ifs with h
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    have hap := b66g_pullback_apply R t q g a ⟨(t, x), rfl⟩ h
      ((b66g_sliceD R t a ⟨(t, x), rfl⟩ 1)⁻¹)
    have hne := b66g_slice_ne R t a ⟨(t, x), rfl⟩ h
    rw [hap, b66g_clm_apply (b66g_sliceD R t a ⟨(t, x), rfl⟩)]
    change _ * (b66g_pull R t 1 g q a x * _) = _
    field_simp
  · symm
    refine Finset.sum_eq_zero fun g _ => ?_
    change _ * (if (t, x) ∈ (R.atlas.A a).source then _ else 0) = 0
    rw [ite_eq_right h, mul_zero]

theorem b66g_homG_top (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {V : Type}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ b4b_Group V) :
    Module.finrank ℂ (b4_HomG ρ (fun g => b4_formRepresentation (R.hG t) g) ⊤) =
      Module.finrank ℂ (b4_HomG ρ (fun g => b4_formAct ℂ (C := rf8_fibre R.C t) g)
        (b3_HolForm ℂ (rf8_fibre R.C t))) := by
  let e : b4_HomG ρ (fun g => b4_formRepresentation (R.hG t) g) ⊤ ≃ₗ[ℂ]
      Representation.IntertwiningMap ρ (b4_formRepresentation (R.hG t)) :=
    { toFun := fun φ => (φ.val).intertwiningMap_of_isIntertwiningMap ρ _ φ.2.2
      invFun := fun ψ => ⟨ψ.toLinearMap, fun _ => trivial, fun g v =>
        LinearMap.congr_fun (ψ.isIntertwining' g) v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, (b4_homGFormEquiv (R.hG t) ρ).finrank_eq]

theorem b66g_primitive_finrank (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) :
    haveI : FiniteDimensional ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) :=
      b3Forms_holForm_finiteDimensional (Module.finrank_self ℂ)
    Module.finrank ℂ ((⊤ : Submodule ℂ (b3_HolForm ℂ (rf8_fibre R.C t))).map
      (∑ g : b4b_Group, (b4b_projectorCoeff g : ℂ) • b4_formRepresentation (R.hG t) g)) = 6 := by
  have : FiniteDimensional ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) :=
    b3Forms_holForm_finiteDimensional (Module.finrank_self ℂ)
  have hq : Function.Injective (b6_branch t.val) :=
    (b6t_polydisc_neighbourhood mr_base R.atlas.hb).2.2.2 t.property
  rw [b63d_finrank_primitive_image (b4_formRepresentation (R.hG t)) ⊤ (fun _ => le_top),
    b66g_homG_top, b66g_homG_top,
    b63d_natural_holo_multiplicity (rf8_fibre R.C t) (R.hG t)
      (b63d_projection mr_base R.C R.atlas.f (b6t_polydisc mr_base) (Subset.refl _) t)
      (R.hk t) (R.hsurj t) (R.hgal t) (b6_branch t.val) hq (R.hbranch t) (R.hrot t),
    b63d_conjugate_holo_multiplicity (rf8_fibre R.C t) (R.hG t)
      (b63d_projection mr_base R.C R.atlas.f (b6t_polydisc mr_base) (Subset.refl _) t)
      (R.hk t) (R.hsurj t) (R.hgal t) (b6_branch t.val) hq (R.hbranch t) (R.hrot t)]

/-- The comparison of retained one-form coefficients with fibre differentials. -/
def b66g_formEquiv (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) :
    b66g_forms R t 1 ≃ₗ[ℂ] b3_HolForm ℂ (rf8_fibre R.C t) where
  toFun q := ⟨b66g_toForm R t q.val, b66g_toForm_mem R t q.property⟩
  map_add' q r := Subtype.ext (map_add (b66g_toForm R t) q.val r.val)
  map_smul' c q := Subtype.ext (map_smul (b66g_toForm R t) c q.val)
  invFun θ := ⟨b66g_ofForm R t θ.val, b66g_ofForm_mem R t θ.property⟩
  left_inv q := Subtype.ext (b66g_ofForm_toForm R t q.property)
  right_inv θ := Subtype.ext (b66g_toForm_ofForm R t θ.property.2)

theorem b66g_formEquiv_projector (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (q : b66g_forms R t 1) :
    ((b66g_formEquiv R t).symm
      ((∑ g : b4b_Group, (b4b_projectorCoeff g : ℂ) • b4_formRepresentation (R.hG t) g)
        (b66g_formEquiv R t q))).val = b66g_projector R t q.val := by
  rw [← (b66g_projector_form R t q.property).2]
  change b66g_ofForm R t _ = b66g_ofForm R t _
  congr 1
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  have hre := Equiv.sum_comp (Equiv.inv b4b_Group) (fun g => (b4b_projectorCoeff g⁻¹ : ℂ) •
    b3_pullback ℂ ℂ (fun x : rf8_fibre R.C t => g • x) (b66g_toForm R t q.val))
  simp only [Equiv.inv_apply, inv_inv] at hre
  refine Eq.trans ?_ (hre.trans (Finset.sum_congr rfl fun g _ => by
    rw [b63l_projectorCoeff_inverse]))
  exact Finset.sum_congr rfl fun g _ => rfl

theorem b66g_primitiveForms_finrank (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) :
    Module.finrank ℂ (b66g_primitiveForms R t) = 6 := by
  have : FiniteDimensional ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) :=
    b3Forms_holForm_finiteDimensional (Module.finrank_self ℂ)
  set P := ∑ g : b4b_Group, (b4b_projectorCoeff g : ℂ) • b4_formRepresentation (R.hG t) g
  set M := b66g_formEquiv R t
  let f := (b66g_forms R t 1).subtype ∘ₗ M.symm.toLinearMap
  have hf : Function.Injective f :=
    (b66g_forms R t 1).injective_subtype.comp M.symm.injective
  have hrange : LinearMap.range ((b66g_projector R t).comp (b66g_forms R t 1).subtype) =
      (LinearMap.range P).map f := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨P (M q), ⟨M q, rfl⟩, b66g_formEquiv_projector R t q⟩
    · rintro ⟨θ, ⟨θ', rfl⟩, rfl⟩
      refine ⟨M.symm θ', ?_⟩
      change b66g_projector R t (M.symm θ').val = (M.symm (P θ')).val
      rw [← b66g_formEquiv_projector R t (M.symm θ'), LinearEquiv.apply_symm_apply]
  have hle : LinearMap.range ((b66g_projector R t).comp (b66g_forms R t 1).subtype) ≤
      b66g_forms R t 1 := by
    rw [hrange]
    rintro x ⟨θ, _, rfl⟩
    exact (M.symm θ).property
  have hprim : b66g_primitiveForms R t =
      LinearMap.range ((b66g_projector R t).comp (b66g_forms R t 1).subtype) :=
    inf_eq_right.mpr hle
  rw [hprim, hrange, ← (Submodule.equivMapOfInjective f hf _).finrank_eq, ← Submodule.map_top]
  exact b66g_primitive_finrank R t

theorem b66g_primitive_comparison_aux (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) :
    (∃ M : b66g_forms R t 1 ≃ₗ[ℂ] b3_HolForm ℂ (rf8_fibre R.C t),
      (∀ (q : b66g_forms R t 1) (a : b66k_Index R) (p : rf8_fibre R.C t),
        p.val ∈ (R.atlas.A a).source → ∀ v : TangentSpace 𝓘(ℂ, ℂ) p,
        (M q).val ⟨p, v⟩ = q.val a p.val.2 *
          (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
            (fun y : rf8_fibre R.C t => (R.atlas.A a y.val).2) p v)) ∧
      ∀ q : b66g_forms R t 1, ∃ qP : b66g_forms R t 1,
        qP.val = b66g_projector R t q.val ∧
        (M qP).val = ∑ g : b4b_Group, (b4b_projectorCoeff g : ℂ) •
          b3_pullback ℂ ℂ (fun x : rf8_fibre R.C t => g • x) (M q).val) ∧
    Module.finrank ℂ (b66g_primitiveForms R t) = 6 := by
  refine ⟨⟨b66g_formEquiv R t, fun q a p hp v => b66g_toForm_apply R t q.property a p hp v,
    fun q => ?_⟩, b66g_primitiveForms_finrank R t⟩
  obtain ⟨hmem, heq⟩ := b66g_projector_form R t q.property
  exact ⟨⟨b66g_ofForm R t _, b66g_ofForm_mem R t hmem⟩, heq, b66g_toForm_ofForm R t hmem.2⟩

theorem b66g_pull_one (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (q : b66g_Coeff R) (g : b4b_Group) :
    b66g_pull R t 1 g q = b66g_ofForm R t
      (b3_pullback ℂ ℂ (fun x : rf8_fibre R.C t => g • x) (b66g_toForm R t q)) := by
  funext a x
  unfold b66g_ofForm
  split_ifs with h
  · have hap := b66g_pullback_apply R t q g a ⟨(t, x), rfl⟩ h
      ((b66g_sliceD R t a ⟨(t, x), rfl⟩ 1)⁻¹)
    have hne := b66g_slice_ne R t a ⟨(t, x), rfl⟩ h
    rw [hap, b66g_clm_apply (b66g_sliceD R t a ⟨(t, x), rfl⟩)]
    change _ = b66g_pull R t 1 g q a x * (_ * _)
    field_simp
  · change (if (t, x) ∈ (R.atlas.A a).source then _ else 0) = 0
    rw [ite_eq_right h]

theorem b66g_pull_one_mem (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 1) (g : b4b_Group) :
    b66g_pull R t 1 g q ∈ b66g_forms R t 1 := by
  rw [b66g_pull_one]
  exact b66g_ofForm_mem R t (b3_pullback_mem_holForm _ (R.hG t g) _ (b66g_toForm_mem R t hq))

theorem b66g_toForm_pull (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 1) (g : b4b_Group) :
    b66g_toForm R t (b66g_pull R t 1 g q) =
      b3_pullback ℂ ℂ (fun x : rf8_fibre R.C t => g • x) (b66g_toForm R t q) := by
  rw [b66g_pull_one]
  exact b66g_toForm_ofForm R t
    (b3_pullback_mem_holForm _ (R.hG t g) _ (b66g_toForm_mem R t hq)).2

theorem b66g_pull_pull (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 1) (g h : b4b_Group) :
    b66g_pull R t 1 g (b66g_pull R t 1 h q) = b66g_pull R t 1 (h * g) q := by
  rw [b66g_pull_one R t (b66g_pull R t 1 h q), b66g_toForm_pull R t hq,
    b4cov_pullback_comp _ _ (R.hG t g) (R.hG t h), b66g_pull_one]
  have hc : ((fun x : rf8_fibre R.C t => h • x) ∘ fun x => g • x) = fun x => (h * g) • x :=
    funext fun x => (mul_smul h g x).symm
  rw [hc]

theorem b66g_pull_product (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (q r : b66g_Coeff R) (g : b4b_Group) :
    b66g_pull R t 2 g (b66g_product R q r) =
      b66g_product R (b66g_pull R t 1 g q) (b66g_pull R t 1 g r) := by
  funext a x
  simp only [b66g_pull, LinearMap.coe_mk, AddHom.coe_mk, b66g_product]
  split_ifs <;> ring_nf

theorem b66g_average_apply (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (P : b66g_Coeff R) :
    b66g_average R t P =
      (Fintype.card b4b_Group : ℂ)⁻¹ • ∑ g : b4b_Group, b66g_pull R t 2 g P := by
  unfold b66g_average
  rw [LinearMap.smul_apply, LinearMap.sum_apply]

theorem b66g_average_product (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q r : b66g_Coeff R} (hq : q ∈ b66g_forms R t 1) (hr : r ∈ b66g_forms R t 1) :
    b66g_average R t (b66g_product R q r) ∈ b66g_forms R t 2 ∧
    ∀ g : b4b_Group, b66g_pull R t 2 g (b66g_average R t (b66g_product R q r)) =
      b66g_average R t (b66g_product R q r) := by
  constructor
  · rw [b66g_average_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => ?_)
    rw [b66g_pull_product]
    exact (b66g_cup_aux R t).2 ⟨_, b66g_pull_one_mem R t hq g⟩ ⟨_, b66g_pull_one_mem R t hr g⟩
  · intro g
    rw [b66g_average_apply, map_smul, map_sum]
    congr 1
    have hre := Equiv.sum_comp (Equiv.mulRight g)
      (fun h => b66g_pull R t 2 h (b66g_product R q r))
    refine Eq.trans ?_ hre
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [b66g_pull_product, b66g_pull_product, b66g_pull_product, b66g_pull_pull R t hq,
      b66g_pull_pull R t hr]
    rfl

theorem b66g_dslope_analytic {D : ℂ → ℂ} {z₀ : ℂ} (hD : AnalyticAt ℂ D z₀) :
    AnalyticAt ℂ (dslope D z₀) z₀ := by
  obtain ⟨p, hp⟩ := hD
  exact hp.has_fpower_series_dslope_fslope.analyticAt

theorem b66g_taylor {φ : ℂ → ℂ} {w₀ : ℂ} (hφ : AnalyticAt ℂ φ w₀) (N : ℕ) :
    ∃ (a : Fin N → ℂ) (ρ : ℂ → ℂ), AnalyticAt ℂ ρ w₀ ∧
      ∀ w, φ w = ∑ i : Fin N, a i * (w - w₀) ^ (i : ℕ) + (w - w₀) ^ N * ρ w := by
  induction N with
  | zero => exact ⟨Fin.elim0, φ, hφ, fun w => by simp⟩
  | succ N ih =>
    obtain ⟨a, ρ, hρ, h⟩ := ih
    refine ⟨Fin.snoc a (ρ w₀), dslope ρ w₀, b66g_dslope_analytic hρ, fun w => ?_⟩
    rw [h w, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    have hs := sub_smul_dslope ρ w₀ w
    rw [smul_eq_mul] at hs
    have : ρ w = ρ w₀ + (w - w₀) * dslope ρ w₀ w := by rw [hs]; ring
    rw [this, pow_succ]
    ring

theorem b66g_principal_part {f : ℂ → ℂ} {w₀ : ℂ} (hf : MeromorphicAt f w₀) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (ρ : ℂ → ℂ), AnalyticAt ℂ ρ w₀ ∧
      ∀ᶠ w in 𝓝[≠] w₀, f w = ρ w + ∑ k : Fin N, c k / (w - w₀) ^ (k.val + 1) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((-(N : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f w₀ := by
    rcases eq_or_ne (meromorphicOrderAt f w₀) ⊤ with h | h
    · exact ⟨0, by rw [h]; exact le_top⟩
    · set a := (meromorphicOrderAt f w₀).untop₀
      have ha : meromorphicOrderAt f w₀ = (a : WithTop ℤ) :=
        (WithTop.coe_untop₀_of_ne_top h).symm
      refine ⟨(-a).toNat, ?_⟩
      rw [ha, WithTop.coe_le_coe]
      omega
  obtain ⟨φ, hφ, hfφ⟩ := TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul hf hN
  obtain ⟨a, ρ, hρ, hφe⟩ := b66g_taylor hφ N
  refine ⟨N, fun k => a (Fin.rev k), ρ, hρ, ?_⟩
  filter_upwards [hfφ, self_mem_nhdsWithin] with w hw hne
  have he : w - w₀ ≠ 0 := sub_ne_zero.mpr hne
  rw [hw, hφe w, smul_eq_mul, mul_add, Finset.mul_sum]
  have hre := Equiv.sum_comp Fin.revPerm (fun k : Fin N => a (Fin.rev k) / (w - w₀) ^ (k.val + 1))
  simp only [Fin.revPerm_apply, Fin.rev_rev] at hre
  rw [← hre, zpow_neg, zpow_natCast, add_comm]
  congr 1
  · field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (Fin.rev i).val + 1 + i.val = N := by
      rw [Fin.val_rev]
      omega
    have hpow : (w - w₀) ^ N = (w - w₀) ^ ((Fin.rev i).val + 1) * (w - w₀) ^ (i : ℕ) := by
      rw [← pow_add, hi]
    rw [hpow]
    field_simp

theorem b66g_residue_simple {D : ℂ → ℂ} {z₀ : ℂ} (hD : AnalyticAt ℂ D z₀)
    (hD' : deriv D z₀ ≠ 0) :
    TauCeti.Contour.residue (fun z => deriv D z / (D z - D z₀) ^ (0 + 1)) z₀ = 1 := by
  have hm : MeromorphicAt (fun z => D z - D z₀) z₀ := (hD.sub analyticAt_const).meromorphicAt
  have hord : meromorphicOrderAt (fun z => D z - D z₀) z₀ = ((1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff hm]
    refine ⟨dslope D z₀, b66g_dslope_analytic hD, by rwa [dslope_same], ?_⟩
    exact Filter.Eventually.of_forall fun z => by
      rw [zpow_one, sub_smul_dslope]
  have h := TauCeti.Contour.residue_logDeriv_eq_meromorphicOrderAt hm hord
  rw [Int.cast_one] at h
  rw [← h]
  congr 1
  funext z
  simp only [logDeriv_apply, zero_add, pow_one]
  rw [deriv_sub_const]

theorem b66g_residue_higher {D : ℂ → ℂ} {z₀ : ℂ} (hD : AnalyticAt ℂ D z₀)
    (hD' : deriv D z₀ ≠ 0) (i : ℕ) :
    TauCeti.Contour.residue (fun z => deriv D z / (D z - D z₀) ^ (i + 1 + 1)) z₀ = 0 := by
  have hψ0 : dslope D z₀ z₀ ≠ 0 := by rwa [dslope_same]
  set ψ := dslope D z₀
  have hψ : AnalyticAt ℂ ψ z₀ := b66g_dslope_analytic hD
  have hDψ : ∀ z, D z - D z₀ = (z - z₀) * ψ z := fun z => by
    rw [← smul_eq_mul, sub_smul_dslope]
  have hDfun : D = fun z => D z₀ + (z - z₀) * ψ z := by
    funext z
    rw [← hDψ z]
    ring
  set χ : ℂ → ℂ := fun z => (ψ z ^ (i + 1))⁻¹
  have hχ : AnalyticAt ℂ χ z₀ := (hψ.pow (i + 1)).inv (pow_ne_zero _ hψ0)
  have hev : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ ψ z ∧ ψ z ≠ 0 :=
    hψ.eventually_analyticAt.and (hψ.continuousAt.eventually_ne hψ0)
  have hkey : (fun z => deriv D z / (D z - D z₀) ^ (i + 1 + 1)) =ᶠ[𝓝[≠] z₀]
      (fun z => (z - z₀) ^ (-((i + 2 : ℕ) : ℤ)) • χ z) +
      (fun z => (z - z₀) ^ (-((i + 1 : ℕ) : ℤ)) •
        ((-(1 / ((i : ℂ) + 1))) * deriv χ z)) := by
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with z ⟨hza, hzn⟩ hz
    have he : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    have hdD : deriv D z = ψ z + (z - z₀) * deriv ψ z := by
      rw [hDfun]
      have h1 : HasDerivAt (fun z => D z₀ + (z - z₀) * ψ z)
          (1 * ψ z + (z - z₀) * deriv ψ z) z :=
        (((hasDerivAt_id z).sub_const z₀).mul hza.differentiableAt.hasDerivAt).const_add _
      rw [h1.deriv, one_mul]
    have hdχ : deriv χ z = -(((i + 1 : ℕ) : ℂ) * ψ z ^ i * deriv ψ z) /
        (ψ z ^ (i + 1)) ^ 2 := by
      have h2 := ((hza.differentiableAt.hasDerivAt.pow (i + 1)).inv (pow_ne_zero _ hzn)).deriv
      simp only [Pi.pow_apply, Nat.add_sub_cancel] at h2
      exact h2
    simp only [Pi.add_apply, smul_eq_mul, χ]
    rw [hdD, hdχ, hDψ z, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow]
    push_cast
    field_simp
    ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hkey]
  have hm1 : MeromorphicAt (fun z => (z - z₀) ^ (-((i + 2 : ℕ) : ℤ)) • χ z) z₀ :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow _).smul hχ.meromorphicAt
  have hχd : AnalyticAt ℂ (fun z => (-(1 / ((i : ℂ) + 1))) * deriv χ z) z₀ :=
    analyticAt_const.mul hχ.deriv
  have hm2 : MeromorphicAt (fun z => (z - z₀) ^ (-((i + 1 : ℕ) : ℤ)) •
      ((-(1 / ((i : ℂ) + 1))) * deriv χ z)) z₀ :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow _).smul hχd.meromorphicAt
  rw [TauCeti.Contour.residue_add hm1 hm2,
    TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (by omega) hχ
      (Filter.Eventually.of_forall fun _ => rfl),
    TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (by omega) hχd
      (Filter.Eventually.of_forall fun _ => rfl)]
  have ht1 : (-1 - (-((i + 2 : ℕ) : ℤ))).toNat = i + 1 := by omega
  have ht2 : (-1 - (-((i + 1 : ℕ) : ℤ))).toNat = i := by omega
  rw [ht1, ht2, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hf : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hi : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  field_simp
  ring

theorem b66g_residue_comp {D f : ℂ → ℂ} {z₀ : ℂ} (hD : AnalyticAt ℂ D z₀)
    (hD' : deriv D z₀ ≠ 0) (hf : MeromorphicAt f (D z₀)) :
    TauCeti.Contour.residue (fun z => f (D z) * deriv D z) z₀ =
      TauCeti.Contour.residue f (D z₀) := by
  obtain ⟨N, c, ρ, hρ, hfe⟩ := b66g_principal_part hf
  rw [TauCeti.Contour.residue_of_laurent_expansion hρ hfe]
  have hT := hD.differentiableAt.hasDerivAt.tendsto_nhdsNE hD'
  have hcomp : (fun z => f (D z) * deriv D z) =ᶠ[𝓝[≠] z₀]
      (fun z => ρ (D z) * deriv D z) +
        ∑ k : Fin N, fun z => c k * (deriv D z / (D z - D z₀) ^ (k.val + 1)) := by
    filter_upwards [hT.eventually hfe] with z hz
    rw [hz, Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hmk : ∀ k : Fin N, MeromorphicAt
      (fun z => c k * (deriv D z / (D z - D z₀) ^ (k.val + 1))) z₀ := fun k =>
    analyticAt_const.meromorphicAt.mul (hD.deriv.meromorphicAt.div
      ((hD.sub analyticAt_const).pow _).meromorphicAt)
  have hρD : AnalyticAt ℂ (fun z => ρ (D z) * deriv D z) z₀ :=
    (AnalyticAt.comp (f := D) hρ hD).mul hD.deriv
  rw [TauCeti.Contour.residue_congr_nhdsNE hcomp,
    TauCeti.Contour.residue_add hρD.meromorphicAt
      (MeromorphicAt.sum fun k _ => hmk k),
    TauCeti.Contour.residue_eq_zero_of_analyticAt hρD, zero_add,
    TauCeti.Contour.residue_sum _ fun k _ => hmk k]
  simp only [TauCeti.Contour.residue_const_mul]
  have hval : ∀ k : Fin N, TauCeti.Contour.residue
      (fun z => deriv D z / (D z - D z₀) ^ (k.val + 1)) z₀ = if k.val = 0 then 1 else 0 := by
    intro k
    rcases Nat.eq_zero_or_eq_succ_pred k.val with h | h
    · rw [ite_eq_left h, h]
      exact b66g_residue_simple hD hD'
    · rw [ite_eq_right (by omega), h]
      exact b66g_residue_higher hD hD' _
  simp only [hval, mul_ite, mul_one, mul_zero]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · rw [dite_eq_left hN, Finset.sum_eq_single ⟨0, hN⟩]
    · simp
    · intro k _ hk
      exact ite_eq_right fun h0 => hk (Fin.ext h0)
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem b66g_refinement_iff (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (g : b4b_Group) (a b : b66k_Index R) (z : ℂ) (hz : (t.val, z) ∈ (R.atlas.A a).target) :
    b66k_totalDeck R g ((R.atlas.A a).symm (t.val, z)) ∈ (R.atlas.A b).source ↔
      z ∈ b66k_refinementDomain R t g a b := by
  constructor
  · intro h
    refine ⟨hz, ?_⟩
    unfold b66k_totalDeck at h
    rwa [← b66k_inverse_slice R t a z hz] at h
  · intro h
    unfold b66k_totalDeck
    rw [← b66k_inverse_slice R t a z hz]
    exact h.2

theorem b66g_refinement_eventually (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (g : b4b_Group) (a b : b66k_Index R) (z : ℂ) (hz : z ∈ b66k_refinementDomain R t g a b) :
    ∀ᶠ w in 𝓝 z, w ∈ b66k_refinementDomain R t g a b := by
  have h := b66k_deck_overlap_nhds R g a b (t.val, z) hz.1
    ((b66g_refinement_iff R t g a b z hz.1).mpr hz)
  have hc : Tendsto (fun w : ℂ => ((t.val, w) : (Fin 10 → ℂ) × ℂ)) (𝓝 z) (𝓝 (t.val, z)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hc.eventually h] with w hw
  exact (b66g_refinement_iff R t g a b w hw.1).mp hw.2

theorem b66g_refinement_point (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (g : b4b_Group) (a b : b66k_Index R) (x : R.C) (ha : (t, x) ∈ (R.atlas.A a).source)
    (hb : (t, g • x) ∈ (R.atlas.A b).source) :
    (R.atlas.A a (t, x)).2 ∈ b66k_refinementDomain R t g a b := by
  have hpa : (t.val, (R.atlas.A a (t, x)).2) = R.atlas.A a (t, x) :=
    Prod.ext (R.atlas.hparam a _ ha).symm rfl
  refine ⟨?_, ?_⟩
  · rw [hpa]
    exact (R.atlas.A a).map_source ha
  · rw [hpa, (R.atlas.A a).left_inv ha]
    exact hb

theorem b66g_deck_value (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (g : b4b_Group) (a b : b66k_Index R) (x : R.C) (ha : (t, x) ∈ (R.atlas.A a).source) :
    b66k_deckCoordinate R t g a b (R.atlas.A a (t, x)).2 = (R.atlas.A b (t, g • x)).2 := by
  have hpa : (t.val, (R.atlas.A a (t, x)).2) = R.atlas.A a (t, x) :=
    Prod.ext (R.atlas.hparam a _ ha).symm rfl
  unfold b66k_deckCoordinate
  rw [hpa, (R.atlas.A a).left_inv ha]

theorem b66g_deck_inverse (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (g : b4b_Group) (a b : b66k_Index R) (z : ℂ) (hz : z ∈ b66k_refinementDomain R t g a b) :
    b66k_deckCoordinate R t g a b z ∈ b66k_refinementDomain R t g⁻¹ b a ∧
    (fun w => b66k_deckCoordinate R t g⁻¹ b a (b66k_deckCoordinate R t g a b w)) =ᶠ[𝓝 z]
      id ∧
    deriv (b66k_deckCoordinate R t g⁻¹ b a) (b66k_deckCoordinate R t g a b z) *
      deriv (b66k_deckCoordinate R t g a b) z = 1 := by
  have hx := b66k_inverse_slice R t a z hz.1
  set x := ((R.atlas.A a).symm (t.val, z)).2
  have hxa : (t, x) ∈ (R.atlas.A a).source := by
    rw [hx]
    exact (R.atlas.A a).map_target hz.1
  have hza : (R.atlas.A a (t, x)).2 = z := by
    rw [hx, (R.atlas.A a).right_inv hz.1]
  have hgx : (t, g • x) ∈ (R.atlas.A b).source := hz.2
  have hmem : b66k_deckCoordinate R t g a b z ∈ b66k_refinementDomain R t g⁻¹ b a := by
    have h1 := b66g_deck_value R t g a b x hxa
    rw [hza] at h1
    rw [h1]
    have h2 := b66g_refinement_point R t g⁻¹ b a (g • x) hgx (by rwa [inv_smul_smul])
    exact h2
  have hid : (fun w => b66k_deckCoordinate R t g⁻¹ b a (b66k_deckCoordinate R t g a b w)) =ᶠ[𝓝 z]
      id := by
    filter_upwards [b66g_refinement_eventually R t g a b z hz] with w hw
    have hxw := b66k_inverse_slice R t a w hw.1
    set y := ((R.atlas.A a).symm (t.val, w)).2
    have hya : (t, y) ∈ (R.atlas.A a).source := by
      rw [hxw]
      exact (R.atlas.A a).map_target hw.1
    have hyw : (R.atlas.A a (t, y)).2 = w := by
      rw [hxw, (R.atlas.A a).right_inv hw.1]
    have h1 := b66g_deck_value R t g a b y hya
    rw [hyw] at h1
    rw [h1, b66g_deck_value R t g⁻¹ b a (g • y) hw.2, inv_smul_smul, hyw]
    rfl
  refine ⟨hmem, hid, ?_⟩
  have hD := (b66k_deckCoordinate_analytic R t g a b z hz).differentiableAt.hasDerivAt
  have hE := (b66k_deckCoordinate_analytic R t g⁻¹ b a _ hmem).differentiableAt.hasDerivAt
  have hc := hE.comp z hD
  have hc' := hc.congr_of_eventuallyEq hid.symm
  have := hc'.unique (hasDerivAt_id z)
  rw [← this]

end HodgeLean.Foundations.Program
