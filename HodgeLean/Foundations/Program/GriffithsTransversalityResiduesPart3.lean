module

public import HodgeLean.Foundations.Program.GriffithsTransversalityDefs
public import HodgeLean.Ported.TauCeti.TauCeti.Analysis.Contour.Residue.LogDeriv
public import HodgeLean.Foundations.Program.GriffithsTransversalityResiduesPart2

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

section B66gCoefficientForms

/-- The fibre one-form with given retained-chart coefficients, read in the own chart. -/
def b66g_cform (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (C : b66k_Index R → ℂ → ℂ) : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ := fun q =>
  C q.proj.val (R.atlas.A q.proj.val q.proj.val).2 * b66g_sliceD R t q.proj.val q.proj q.2

theorem b66g_cform_apply (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (C : b66k_Index R → ℂ → ℂ)
    (hlaw : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      C a (R.atlas.A a (t, x)).2 = b66k_vertical R t a b x * C b (R.atlas.A b (t, x)).2)
    (p : rf8_fibre R.C t) (hp : p.val.2 ∉ S) (a : b66k_Index R)
    (ha : p.val ∈ (R.atlas.A a).source) (w : ℂ) :
    b66g_cform R t C ⟨p, w⟩ = C a (R.atlas.A a p.val).2 * b66g_sliceD R t a p w := by
  have hc : p.val ∈ (R.atlas.A p.val).source := (R.atlas.hA p.val).1
  have hl := hlaw a p.val p.val.2 hp ((b66g_mem_source R t a p).mp ha)
    ((b66g_mem_source R t p.val p).mp hc)
  rw [← b66g_fibre_val R t p] at hl
  change C p.val (R.atlas.A p.val p.val).2 * b66g_sliceD R t p.val p w = _
  rw [b66g_slice_change R t a p.val p ha hc w, hl]
  ring

theorem b66g_cform_lin (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (C : b66k_Index R → ℂ → ℂ) (x : rf8_fibre R.C t) (c u w : ℂ) :
    b66g_cform R t C ⟨x, c * u + w⟩ =
      c * b66g_cform R t C ⟨x, u⟩ + b66g_cform R t C ⟨x, w⟩ := by
  unfold b66g_cform
  simp only
  rw [b66g_clm_apply (b66g_sliceD R t x.val x) (c * u + w),
    b66g_clm_apply (b66g_sliceD R t x.val x) u, b66g_clm_apply (b66g_sliceD R t x.val x) w]
  ring

theorem b66g_cform_loc (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (C : b66k_Index R → ℂ → ℂ)
    (hlaw : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      C a (R.atlas.A a (t, x)).2 = b66k_vertical R t a b x * C b (R.atlas.A b (t, x)).2)
    (x₀ : rf8_fibre R.C t) :
    HurwitzPrymRR_loc (Module.finrank_self ℂ) (b66g_cform R t C) x₀ =ᶠ[𝓝[≠] 0]
      fun τ => C x₀.val
        ((b66g_slice R t x₀.val ∘ (extChartAt 𝓘(ℂ, ℂ) x₀).symm)
          (extChartAt 𝓘(ℂ, ℂ) x₀ x₀ + τ * b4cov_lineEquiv (Module.finrank_self ℂ) 1)) *
        deriv (fun σ => (b66g_slice R t x₀.val ∘ (extChartAt 𝓘(ℂ, ℂ) x₀).symm)
          (extChartAt 𝓘(ℂ, ℂ) x₀ x₀ + σ * b4cov_lineEquiv (Module.finrank_self ℂ) 1)) τ := by
  set e := extChartAt 𝓘(ℂ, ℂ) x₀
  set a₀ := x₀.val
  set c₀ := b4cov_lineEquiv (Module.finrank_self ℂ) 1
  set hh := b66g_slice R t a₀ ∘ e.symm
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have := (b4cov_lineEquiv (Module.finrank_self ℂ)).injective (h0.trans (map_zero _).symm)
    exact one_ne_zero this
  have hx₀e : x₀ ∈ e.source := mem_extChartAt_source x₀
  have hex : e x₀ ∈ e.target := e.map_source hx₀e
  have ha₀ : x₀.val ∈ (R.atlas.A a₀).source := (R.atlas.hA a₀).1
  have hopen := b66g_open_source R t a₀
  set B : Set (rf8_fibre R.C t) :=
    (fun x : R.C => (⟨(t, x), rfl⟩ : rf8_fibre R.C t)) '' (↑S : Set R.C) \ {x₀}
  have hBf : B.Finite := (S.finite_toSet.image _).sdiff
  have hBc : Bᶜ ∈ 𝓝 x₀ := by
    refine (hBf.isClosed.isOpen_compl).mem_nhds ?_
    intro hx
    exact hx.2 rfl
  have hsc : Tendsto (fun τ : ℂ => e x₀ + τ * c₀) (𝓝 0) (𝓝 (e x₀)) := by
    have : Continuous (fun τ : ℂ => e x₀ + τ * c₀) := by fun_prop
    simpa using this.tendsto 0
  have hsymc : Tendsto (fun τ : ℂ => e.symm (e x₀ + τ * c₀)) (𝓝 0) (𝓝 x₀) := by
    have := (continuousAt_extChartAt_symm'' hex).tendsto.comp hsc
    rwa [e.left_inv hx₀e] at this
  have hev1 : ∀ᶠ τ in 𝓝 (0 : ℂ), e x₀ + τ * c₀ ∈ e.target :=
    hsc.eventually (extChartAt_target_mem_nhds' hex)
  have hev2 : ∀ᶠ τ in 𝓝 (0 : ℂ), e.symm (e x₀ + τ * c₀) ∈
      {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A a₀).source} :=
    hsymc.eventually (hopen.mem_nhds ha₀)
  have hev3 : ∀ᶠ τ in 𝓝 (0 : ℂ), e.symm (e x₀ + τ * c₀) ∈ Bᶜ :=
    hsymc.eventually hBc
  filter_upwards [nhdsWithin_le_nhds hev1, nhdsWithin_le_nhds hev2, nhdsWithin_le_nhds hev3,
    self_mem_nhdsWithin] with τ h1 h2 h3 h4
  set y := e.symm (e x₀ + τ * c₀)
  have hy : y ∈ e.source := e.map_target h1
  have hyx : y ≠ x₀ := by
    intro hyx
    have := e.right_inv h1
    rw [show e.symm (e x₀ + τ * c₀) = y from rfl, hyx] at this
    have h5 : τ * c₀ = 0 := by linear_combination -this
    exact h4 (mul_eq_zero.mp h5 |>.resolve_right hc₀)
  have hyS : y.val.2 ∉ S := fun hS => h3 ⟨⟨y.val.2, hS, b66g_fibre_mk R t y⟩, hyx⟩
  obtain ⟨hyan, _, hD⟩ := b66g_slice_chart R t a₀ x₀ y hy h2
  have hey : e y = e x₀ + τ * c₀ := e.right_inv h1
  have hdΦ : deriv (fun σ => hh (e x₀ + σ * c₀)) τ = deriv hh (e x₀ + τ * c₀) * c₀ := by
    rw [hey] at hyan
    have hs : HasDerivAt (fun σ : ℂ => e x₀ + σ * c₀) c₀ τ := by
      simpa using ((hasDerivAt_id τ).mul_const c₀).const_add (e x₀)
    exact (hyan.differentiableAt.hasDerivAt.comp τ hs).deriv
  change b4cov_coef (b66g_cform R t C) x₀ c₀
    (e x₀ + b4cov_lineEquiv (Module.finrank_self ℂ) τ) = _
  rw [b66g_lineEquiv_apply τ]
  unfold b4cov_coef
  change b66g_cform R t C ⟨y, b4cov_vec x₀ y c₀⟩ = _
  refine (b66g_cform_apply R t S C hlaw y hyS a₀ h2 (b4cov_vec x₀ y c₀)).trans ?_
  have hk : b66g_sliceD R t a₀ y (b4cov_vec x₀ y c₀) = deriv hh (e x₀ + τ * c₀) * c₀ := by
    refine (hD _).trans ?_
    rw [b66g_chartD_vec R t x₀ y hy, hey]
  rw [hk, hdΦ]
  rfl

theorem b66g_own_domain (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (x : R.C) :
    (R.atlas.A (t, x) (t, x)).2 ∈ b66k_domain R t (t, x) := by
  have hxa : (t, x) ∈ (R.atlas.A (t, x)).source := (R.atlas.hA _).1
  show (t.val, (R.atlas.A (t, x) (t, x)).2) ∈ (R.atlas.A (t, x)).target
  rw [← (b66g_chart_slice R t (t, x) x hxa).1]
  exact (R.atlas.A (t, x)).map_source hxa

theorem b66g_cform_res (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (C : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (C a) z)
    (hlaw : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      C a (R.atlas.A a (t, x)).2 = b66k_vertical R t a b x * C b (R.atlas.A b (t, x)).2)
    (x₀ : rf8_fibre R.C t) :
    MeromorphicAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) (b66g_cform R t C) x₀) 0 ∧
    TauCeti.Contour.residue
      (HurwitzPrymRR_loc (Module.finrank_self ℂ) (b66g_cform R t C) x₀) 0 =
      TauCeti.Contour.residue (C x₀.val) (R.atlas.A x₀.val x₀.val).2 := by
  have hloc := b66g_cform_loc R t S C hlaw x₀
  set e := extChartAt 𝓘(ℂ, ℂ) x₀
  set c₀ := b4cov_lineEquiv (Module.finrank_self ℂ) 1
  set hh := b66g_slice R t x₀.val ∘ e.symm
  set Φ : ℂ → ℂ := fun σ => hh (e x₀ + σ * c₀)
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have := (b4cov_lineEquiv (Module.finrank_self ℂ)).injective (h0.trans (map_zero _).symm)
    exact one_ne_zero this
  have ha₀ : x₀.val ∈ (R.atlas.A x₀.val).source := (R.atlas.hA x₀.val).1
  obtain ⟨hhan, hhd, _⟩ := b66g_slice_chart R t x₀.val x₀ x₀ (mem_extChartAt_source x₀) ha₀
  have hs : HasDerivAt (fun σ : ℂ => e x₀ + σ * c₀) c₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const c₀).const_add (e x₀)
  have hsa : AnalyticAt ℂ (fun σ : ℂ => e x₀ + σ * c₀) 0 := by fun_prop
  have hh0 : (fun σ : ℂ => e x₀ + σ * c₀) 0 = e x₀ := by simp
  have hhan' : AnalyticAt ℂ hh ((fun σ : ℂ => e x₀ + σ * c₀) 0) := by
    rw [hh0]
    exact hhan
  have hΦ : AnalyticAt ℂ Φ 0 := AnalyticAt.comp (f := fun σ : ℂ => e x₀ + σ * c₀) hhan' hsa
  have hΦd : deriv Φ 0 ≠ 0 := by
    change deriv (hh ∘ fun σ : ℂ => e x₀ + σ * c₀) 0 ≠ 0
    rw [(hhan'.differentiableAt.hasDerivAt.comp 0 hs).deriv]
    simp only [zero_mul, add_zero]
    exact mul_ne_zero hhd hc₀
  have hΦ0 : Φ 0 = (R.atlas.A x₀.val x₀.val).2 := by
    simp only [Φ, hh, zero_mul, add_zero, Function.comp_apply,
      e.left_inv (mem_extChartAt_source x₀)]
    rfl
  have hm := hmero x₀.val _ (b66g_slice_domain R t x₀.val x₀ ha₀)
  change MeromorphicAt (C x₀.val) (R.atlas.A x₀.val x₀.val).2 at hm
  rw [← hΦ0] at hm
  have hcm : MeromorphicAt (fun τ => C x₀.val (Φ τ) * deriv Φ τ) 0 :=
    (hm.comp_analyticAt hΦ).mul hΦ.deriv.meromorphicAt
  refine ⟨hcm.congr hloc.symm, ?_⟩
  rw [TauCeti.Contour.residue_congr_nhdsNE hloc, ← hΦ0]
  exact b66g_residue_comp hΦ hΦd hm

theorem b66g_cform_residue_sum (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (C : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (C a) z)
    (hreg : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (C a) z)
    (hlaw : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      C a (R.atlas.A a (t, x)).2 = b66k_vertical R t a b x * C b (R.atlas.A b (t, x)).2) :
    ∑ x ∈ S, TauCeti.Contour.residue (C (t, x)) (R.atlas.A (t, x) (t, x)).2 = 0 := by
  set θ := b66g_cform R t C
  have hres := b66g_cform_res R t S C hmero hlaw
  have hlin : HurwitzPrymRR_IsLinear θ := fun x c u w => b66g_cform_lin R t C x c u w
  let w : b4c_MeroForm ℂ (rf8_fibre R.C t) (Module.finrank_self ℂ) :=
    ⟨θ, hlin, fun x => (hres x).1⟩
  have hsum := b4c_residue_sum (Module.finrank_self ℂ) w
  have hsupp : Function.support (fun x => b4c_res (hE := Module.finrank_self ℂ)
      (w : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ) x) ⊆ ↑(S.map (b66g_pt R t)) := by
    intro p hp
    by_contra hnot
    apply hp
    have hpS : p.val.2 ∉ S := by
      intro hm
      apply hnot
      refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p.val.2, hm, ?_⟩)
      exact b66g_fibre_mk R t p
    change TauCeti.Contour.residue (HurwitzPrymRR_loc (Module.finrank_self ℂ) θ p) 0 = 0
    rw [(hres p).2]
    apply TauCeti.Contour.residue_eq_zero_of_analyticAt
    have ha : p.val ∈ (R.atlas.A p.val).source := (R.atlas.hA p.val).1
    apply hreg p.val _ (b66g_slice_domain R t p.val p ha)
    rw [b66g_inv_slice R t p.val p ha]
    exact hpS
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_map] at hsum
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun x _ => ?_
  exact ((hres (b66g_pt R t x)).2).symm

theorem b66g_residueSum_sub (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (v v' : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
    (hmero' : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v' a) z)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) :
    b66g_residueSum R t S v q - b66g_residueSum R t S v' q =
      ∑ x ∈ S, TauCeti.Contour.residue
        (fun z => (v (t, x) z - v' (t, x) z) * q (t, x) ((R.atlas.A (t, x)).symm (t.val, z)).2)
        (R.atlas.A (t, x) (t, x)).2 := by
  obtain ⟨hqa, _, _⟩ := b66g_forms_spec R t m hq
  unfold b66g_residueSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hdom := b66g_own_domain R t x
  have hq' := (hqa (t, x) _ hdom).meromorphicAt
  have h1 : MeromorphicAt (fun z => v (t, x) z * q (t, x) ((R.atlas.A (t, x)).symm (t.val, z)).2)
      (R.atlas.A (t, x) (t, x)).2 := (hmero _ _ hdom).mul hq'
  have h2 : MeromorphicAt (fun z => v' (t, x) z * q (t, x) ((R.atlas.A (t, x)).symm (t.val, z)).2)
      (R.atlas.A (t, x) (t, x)).2 := (hmero' _ _ hdom).mul hq'
  rw [← TauCeti.Contour.residue_sub h1 h2]
  congr 1
  funext z
  simp only [Pi.sub_apply]
  ring

theorem b66g_split_unique (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (u : b66k_Cochain R) (S S' : Finset R.C) (v v' : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
    (hreg : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → u a b x = b66k_boundary R t v a b x)
    (hmero' : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v' a) z)
    (hreg' : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S' → AnalyticAt ℂ (v' a) z)
    (hv' : ∀ a b x, x ∉ S' → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → u a b x = b66k_boundary R t v' a b x)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 2) :
    b66g_residueSum R t S v q = b66g_residueSum R t S' v' q := by
  obtain ⟨hqa, hql, _⟩ := b66g_forms_spec R t 2 hq
  set T := S ∪ S'
  rw [← b66g_residueSum_extend R t S T v hreg hq Finset.subset_union_left,
    ← b66g_residueSum_extend R t S' T v' hreg' hq Finset.subset_union_right,
    ← sub_eq_zero, b66g_residueSum_sub R t T v v' hmero hmero' hq]
  apply b66g_cform_residue_sum R t T
    (fun a z => (v a z - v' a z) * q a ((R.atlas.A a).symm (t.val, z)).2)
  · intro a z hz
    exact ((hmero a z hz).sub (hmero' a z hz)).mul (hqa a z hz).meromorphicAt
  · intro a z hz hT
    have h1 : ((R.atlas.A a).symm (t.val, z)).2 ∉ S := fun h => hT (Finset.mem_union_left _ h)
    have h2 : ((R.atlas.A a).symm (t.val, z)).2 ∉ S' := fun h => hT (Finset.mem_union_right _ h)
    exact ((hreg a z hz h1).sub (hreg' a z hz h2)).mul (hqa a z hz)
  · intro a b x hx ha hb
    have hxS : x ∉ S := fun h => hx (Finset.mem_union_left _ h)
    have hxS' : x ∉ S' := fun h => hx (Finset.mem_union_right _ h)
    have e1 := hv a b x hxS ha hb
    have e2 := hv' a b x hxS' ha hb
    simp only [b66k_boundary, ite_eq_left (show (t, x) ∈ (R.atlas.A a).source ∩
      (R.atlas.A b).source from ⟨ha, hb⟩)] at e1 e2
    rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t b x hb).2, hql a b x ha hb]
    linear_combination (b66k_vertical R t a b x * q b x) * (e2 - e1)

theorem b66g_residueSum_add (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (v v' : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
    (hmero' : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v' a) z)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) :
    b66g_residueSum R t S (v + v') q =
      b66g_residueSum R t S v q + b66g_residueSum R t S v' q := by
  obtain ⟨hqa, _, _⟩ := b66g_forms_spec R t m hq
  unfold b66g_residueSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hdom := b66g_own_domain R t x
  have hq' := (hqa (t, x) _ hdom).meromorphicAt
  have h1 : MeromorphicAt (fun z => v (t, x) z * q (t, x) ((R.atlas.A (t, x)).symm (t.val, z)).2)
      (R.atlas.A (t, x) (t, x)).2 := (hmero _ _ hdom).mul hq'
  have h2 : MeromorphicAt (fun z => v' (t, x) z * q (t, x) ((R.atlas.A (t, x)).symm (t.val, z)).2)
      (R.atlas.A (t, x) (t, x)).2 := (hmero' _ _ hdom).mul hq'
  rw [← TauCeti.Contour.residue_add h1 h2]
  congr 1
  funext z
  simp only [Pi.add_apply]
  ring

theorem b66g_residueSum_vsmul (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ) (c : ℂ) (q : b66g_Coeff R) :
    b66g_residueSum R t S (c • v) q = c * b66g_residueSum R t S v q := by
  unfold b66g_residueSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← TauCeti.Contour.residue_const_mul]
  congr 1
  funext z
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem b66g_residueSum_qadd (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
    {q r : b66g_Coeff R} (hq : q ∈ b66g_forms R t 2) (hr : r ∈ b66g_forms R t 2) :
    b66g_residueSum R t S v (q + r) =
      b66g_residueSum R t S v q + b66g_residueSum R t S v r := by
  have h := b66g_residueSum_sum R t S v hmero (Finset.univ : Finset (Fin 2)) ![q, r]
    (fun i => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using h

theorem b66g_boundary_add (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (v w : b66k_Index R → ℂ → ℂ) :
    b66k_boundary R t (v + w) = b66k_boundary R t v + b66k_boundary R t w := by
  funext a b x
  simp only [b66k_boundary, Pi.add_apply]
  split_ifs <;> ring

theorem b66g_boundary_smul (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (c : ℂ) (v : b66k_Index R → ℂ → ℂ) :
    b66k_boundary R t (c • v) = c • b66k_boundary R t v := by
  funext a b x
  simp only [b66k_boundary, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Residue pairing of a holomorphic tangent cocycle, through a chosen splitting. -/
def b66g_resPair (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (u : ↥(b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t)))
    (q : b66g_Coeff R) : ℂ :=
  b66g_residueSum R t (Classical.choose (b66g_meromorphic_splitting_aux R t u.val u.property))
    (Classical.choose (Classical.choose_spec
      (b66g_meromorphic_splitting_aux R t u.val u.property))) q

theorem b66g_resPair_eq (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (u : ↥(b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t)))
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
    (hreg : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → u.val a b x = b66k_boundary R t v a b x)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 2) :
    b66g_resPair R t u q = b66g_residueSum R t S v q := by
  have h := Classical.choose_spec (Classical.choose_spec
    (b66g_meromorphic_splitting_aux R t u.val u.property))
  exact b66g_split_unique R t u.val _ S _ v h.1 h.2.1 h.2.2 hmero hreg hv hq

theorem b66g_resPair_split (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (u : ↥(b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t))) :
    ∃ (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ),
      (∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z) ∧
      (∀ a z, z ∈ b66k_domain R t a →
        ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z) ∧
      (∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A b).source → u.val a b x = b66k_boundary R t v a b x) :=
  b66g_meromorphic_splitting_aux R t u.val u.property

theorem b66g_resPair_add (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (u w : ↥(b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t)))
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 2) :
    b66g_resPair R t (u + w) q = b66g_resPair R t u q + b66g_resPair R t w q := by
  obtain ⟨S, v, h1, h2, h3⟩ := b66g_resPair_split R t u
  obtain ⟨S', v', h1', h2', h3'⟩ := b66g_resPair_split R t w
  rw [b66g_resPair_eq R t u S v h1 h2 h3 hq, b66g_resPair_eq R t w S' v' h1' h2' h3' hq,
    ← b66g_residueSum_extend R t S (S ∪ S') v h2 hq Finset.subset_union_left,
    ← b66g_residueSum_extend R t S' (S ∪ S') v' h2' hq Finset.subset_union_right,
    ← b66g_residueSum_add R t _ v v' h1 h1' hq]
  apply b66g_resPair_eq R t (u + w) (S ∪ S') (v + v')
    (fun a z hz => (h1 a z hz).add (h1' a z hz))
    (fun a z hz hS => (h2 a z hz fun h => hS (Finset.mem_union_left _ h)).add
      (h2' a z hz fun h => hS (Finset.mem_union_right _ h)))
    (fun a b x hx ha hb => ?_) hq
  rw [b66g_boundary_add, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    ← h3 a b x (fun h => hx (Finset.mem_union_left _ h)) ha hb,
    ← h3' a b x (fun h => hx (Finset.mem_union_right _ h)) ha hb]
  rfl

theorem b66g_resPair_smul (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (c : ℂ)
    (u : ↥(b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t)))
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 2) :
    b66g_resPair R t (c • u) q = c * b66g_resPair R t u q := by
  obtain ⟨S, v, h1, h2, h3⟩ := b66g_resPair_split R t u
  rw [b66g_resPair_eq R t u S v h1 h2 h3 hq, ← b66g_residueSum_vsmul]
  apply b66g_resPair_eq R t (c • u) S (c • v)
    (fun a z hz => (h1 a z hz).const_smul c)
    (fun a z hz hS => (h2 a z hz hS).const_smul (c := c))
    (fun a b x hx ha hb => ?_) hq
  rw [b66g_boundary_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    ← h3 a b x hx ha hb]
  rfl

theorem b66g_resPair_boundary (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (u : ↥(b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t)))
    (hb : u.val ∈ b66k_boundaries R t) {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 2) :
    b66g_resPair R t u q = 0 := by
  obtain ⟨v, hv, hu⟩ := b66k_boundary_representation R t u.val hb
  rw [b66g_resPair_eq R t u ∅ v (fun a z hz => (hv a z hz).meromorphicAt)
    (fun a z hz _ => hv a z hz) (fun a b x _ _ _ => by rw [hu]) hq]
  simp [b66g_residueSum]

theorem b66g_serre_functional (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) :
    ∃ E : b66k_cechH1 R t →ₗ[ℂ] Module.Dual ℂ (b66g_forms R t 2),
      ∀ (u : b66k_Cochain R)
      (_hu : u ∈ b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t))
      (c : b66k_cechH1 R t) (_hc : c.val = (b66k_boundaries R t).mkQ u)
      (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
      (_hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
      (_hreg : ∀ a z, z ∈ b66k_domain R t a →
        ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
      (_hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A b).source →
        u a b x = b66k_boundary R t v a b x) (q : b66g_forms R t 2),
      E c q = b66g_residueSum R t S v q.val := by
  let Z := b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t)
  let Φ : Z →ₗ[ℂ] Module.Dual ℂ (b66g_forms R t 2) :=
    LinearMap.mk₂ ℂ (fun (u : Z) (q : b66g_forms R t 2) => b66g_resPair R t u q.val)
      (fun u w q => b66g_resPair_add R t u w q.property)
      (fun c u q => b66g_resPair_smul R t c u q.property)
      (fun u q r => by
        obtain ⟨S, v, h1, h2, h3⟩ := b66g_resPair_split R t u
        change b66g_resPair R t u (q.val + r.val) = _
        rw [b66g_resPair_eq R t u S v h1 h2 h3 (add_mem q.property r.property),
          b66g_resPair_eq R t u S v h1 h2 h3 q.property,
          b66g_resPair_eq R t u S v h1 h2 h3 r.property]
        exact b66g_residueSum_qadd R t S v h1 q.property r.property)
      (fun c u q => by
        obtain ⟨S, v, h1, h2, h3⟩ := b66g_resPair_split R t u
        change b66g_resPair R t u (c • q.val) = c * _
        rw [b66g_resPair_eq R t u S v h1 h2 h3 (Submodule.smul_mem _ c q.property),
          b66g_resPair_eq R t u S v h1 h2 h3 q.property]
        exact b66g_residueSum_smul R t S v c q.val)
  let f : Z →ₗ[ℂ] b66k_Quotient R t := (b66k_boundaries R t).mkQ ∘ₗ Z.subtype
  have hker : LinearMap.ker f ≤ LinearMap.ker Φ := by
    intro u hu
    have hb : u.val ∈ b66k_boundaries R t :=
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hu)
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro q
    exact b66g_resPair_boundary R t u hb q.property
  have hrange : LinearMap.range f = b66k_cechH1 R t := by
    simp only [f, LinearMap.range_comp, Submodule.range_subtype]
    rfl
  refine ⟨(LinearMap.ker f).liftQ Φ hker ∘ₗ f.quotKerEquivRange.symm.toLinearMap ∘ₗ
    (LinearEquiv.ofEq _ _ hrange.symm).toLinearMap, ?_⟩
  intro u hu c hc S v hmero hreg hv q
  have he : f.quotKerEquivRange.symm (LinearEquiv.ofEq _ _ hrange.symm c) =
      (LinearMap.ker f).mkQ ⟨u, hu⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    simp only [LinearEquiv.coe_ofEq_apply, Submodule.mkQ_apply,
      LinearMap.quotKerEquivRange_apply_mk]
    exact hc
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, he,
    Submodule.liftQ_apply, Submodule.mkQ_apply]
  exact b66g_resPair_eq R t ⟨u, hu⟩ S v hmero hreg hv q.property

end B66gCoefficientForms
section B66gOrders

/-- Coefficient of a retained differential in the chart coordinate. -/
def b66g_coef (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (q : b66g_Coeff R)
    (a : b66k_Index R) : ℂ → ℂ := fun z => q a ((R.atlas.A a).symm (t.val, z)).2

theorem b66g_chartPhi (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (x₀ : rf8_fibre R.C t) :
    AnalyticAt ℂ (fun τ => (b66g_slice R t x₀.val ∘ (extChartAt 𝓘(ℂ, ℂ) x₀).symm)
      (extChartAt 𝓘(ℂ, ℂ) x₀ x₀ + τ * b4cov_lineEquiv (Module.finrank_self ℂ) 1)) 0 ∧
    deriv (fun τ => (b66g_slice R t x₀.val ∘ (extChartAt 𝓘(ℂ, ℂ) x₀).symm)
      (extChartAt 𝓘(ℂ, ℂ) x₀ x₀ + τ * b4cov_lineEquiv (Module.finrank_self ℂ) 1)) 0 ≠ 0 ∧
    (fun τ => (b66g_slice R t x₀.val ∘ (extChartAt 𝓘(ℂ, ℂ) x₀).symm)
      (extChartAt 𝓘(ℂ, ℂ) x₀ x₀ + τ * b4cov_lineEquiv (Module.finrank_self ℂ) 1)) 0 =
      (R.atlas.A x₀.val x₀.val).2 := by
  set e := extChartAt 𝓘(ℂ, ℂ) x₀
  set c₀ := b4cov_lineEquiv (Module.finrank_self ℂ) 1
  set hh := b66g_slice R t x₀.val ∘ e.symm
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have := (b4cov_lineEquiv (Module.finrank_self ℂ)).injective (h0.trans (map_zero _).symm)
    exact one_ne_zero this
  have ha₀ : x₀.val ∈ (R.atlas.A x₀.val).source := (R.atlas.hA x₀.val).1
  obtain ⟨hhan, hhd, _⟩ := b66g_slice_chart R t x₀.val x₀ x₀ (mem_extChartAt_source x₀) ha₀
  have hs : HasDerivAt (fun σ : ℂ => e x₀ + σ * c₀) c₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const c₀).const_add (e x₀)
  have hsa : AnalyticAt ℂ (fun σ : ℂ => e x₀ + σ * c₀) 0 := by fun_prop
  have hh0 : (fun σ : ℂ => e x₀ + σ * c₀) 0 = e x₀ := by simp
  have hhan' : AnalyticAt ℂ hh ((fun σ : ℂ => e x₀ + σ * c₀) 0) := by
    rw [hh0]
    exact hhan
  refine ⟨AnalyticAt.comp (f := fun σ : ℂ => e x₀ + σ * c₀) hhan' hsa, ?_, ?_⟩
  · change deriv (hh ∘ fun σ : ℂ => e x₀ + σ * c₀) 0 ≠ 0
    rw [(hhan'.differentiableAt.hasDerivAt.comp 0 hs).deriv]
    simp only [zero_mul, add_zero]
    exact mul_ne_zero hhd hc₀
  · simp only [hh, zero_mul, add_zero, Function.comp_apply,
      e.left_inv (mem_extChartAt_source x₀)]
    rfl

theorem b66g_cform_order (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (C : b66k_Index R → ℂ → ℂ)
    (hlaw : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      C a (R.atlas.A a (t, x)).2 = b66k_vertical R t a b x * C b (R.atlas.A b (t, x)).2)
    (x₀ : rf8_fibre R.C t) :
    meromorphicOrderAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) (b66g_cform R t C) x₀) 0 =
      meromorphicOrderAt (C x₀.val) (R.atlas.A x₀.val x₀.val).2 := by
  obtain ⟨hΦ, hΦd, hΦ0⟩ := b66g_chartPhi R t x₀
  rw [meromorphicOrderAt_congr (b66g_cform_loc R t S C hlaw x₀)]
  set Φ := fun τ => (b66g_slice R t x₀.val ∘ (extChartAt 𝓘(ℂ, ℂ) x₀).symm)
      (extChartAt 𝓘(ℂ, ℂ) x₀ x₀ + τ * b4cov_lineEquiv (Module.finrank_self ℂ) 1)
  have he : (fun τ => C x₀.val (Φ τ) * deriv Φ τ) = deriv Φ * (C x₀.val ∘ Φ) := by
    funext τ
    simp only [Pi.mul_apply, Function.comp_apply]
    ring
  rw [he, meromorphicOrderAt_mul_of_ne_zero hΦ.deriv hΦd,
    meromorphicOrderAt_comp_of_deriv_ne_zero hΦ hΦd, hΦ0]

theorem b66g_deg_eq_sum (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (w : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ)
    (hfin : (Function.support (b4c_ordForm (hE := Module.finrank_self ℂ) w)).Finite)
    (F : Finset (rf8_fibre R.C t))
    (hF : Function.support (b4c_ordForm (hE := Module.finrank_self ℂ) w) ⊆ F) :
    b4c_deg (b4c_divForm (hE := Module.finrank_self ℂ) w) =
      ∑ x ∈ F, b4c_ordForm (hE := Module.finrank_self ℂ) w x := by
  unfold b4c_divForm b4c_deg
  simp only [hfin, ↓reduceDIte]
  rw [Finsupp.onFinset_sum _ (fun _ => rfl)]
  apply Finset.sum_subset
  · intro x hx
    exact hF ((Set.Finite.mem_toFinset hfin).mp hx)
  · intro x _ hx
    by_contra h
    exact hx ((Set.Finite.mem_toFinset hfin).mpr h)

theorem b66g_coef_analytic (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (x : R.C) :
    AnalyticAt ℂ (b66g_coef R t q (t, x)) (R.atlas.A (t, x) (t, x)).2 :=
  (b66g_forms_spec R t m hq).1 _ _ (b66g_own_domain R t x)

theorem b66g_coef_order_ne_top (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (hq0 : q ≠ 0) (x : R.C) :
    meromorphicOrderAt (b66g_coef R t q (t, x)) (R.atlas.A (t, x) (t, x)).2 ≠ ⊤ := by
  set a : b66k_Index R := (t, x)
  set z₀ := (R.atlas.A a (t, x)).2
  have hz₀ : z₀ ∈ b66k_domain R t a := b66g_own_domain R t x
  have hxa : (t, x) ∈ (R.atlas.A a).source := (R.atlas.hA _).1
  obtain ⟨W, hW, hiso⟩ := b66g_form_isolated R t hq hq0 (b66g_pt R t x)
  have hpt0 : b66g_pt R t ((R.atlas.A a).symm (t.val, z₀)).2 = b66g_pt R t x := by
    rw [(b66g_chart_slice R t a x hxa).2]
  have htend := (b66g_pt_continuous R t a z₀ hz₀).tendsto
  rw [hpt0] at htend
  have hopen : IsOpen (b66k_domain R t a) :=
    (R.atlas.A a).open_target.preimage (continuous_const.prodMk continuous_id)
  have hne : ∀ᶠ z in 𝓝[≠] z₀, b66g_coef R t q a z ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (htend.eventually hW),
      nhdsWithin_le_nhds (hopen.mem_nhds hz₀), self_mem_nhdsWithin] with z h1 h2 h3
    have hsrc : (b66g_pt R t ((R.atlas.A a).symm (t.val, z)).2).val ∈ (R.atlas.A a).source := by
      change (t, ((R.atlas.A a).symm (t.val, z)).2) ∈ (R.atlas.A a).source
      rw [b66k_inverse_slice R t a z h2]
      exact (R.atlas.A a).map_target h2
    have hneq : b66g_pt R t ((R.atlas.A a).symm (t.val, z)).2 ≠ b66g_pt R t x := by
      intro heq
      apply h3
      have hx : ((R.atlas.A a).symm (t.val, z)).2 = x := (b66g_pt R t).injective heq
      have := congrArg (fun y => (R.atlas.A a y).2) (b66k_inverse_slice R t a z h2)
      simp only [(R.atlas.A a).right_inv h2] at this
      rw [hx] at this
      exact this.symm
    have h4 := hiso _ h1 hneq
    intro hz
    apply h4
    exact (b66g_form_zero_iff R t hq a _ hsrc).mp hz
  intro htop
  have h0 := meromorphicOrderAt_eq_top_iff.mp htop
  obtain ⟨z, hz1, hz2⟩ := (h0.and hne).exists
  exact hz2 hz1

theorem b66g_cform_mero (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (C : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (C a) z)
    (hlaw : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      C a (R.atlas.A a (t, x)).2 = b66k_vertical R t a b x * C b (R.atlas.A b (t, x)).2) :
    b4c_IsMeroForm (Module.finrank_self ℂ) (b66g_cform R t C) :=
  ⟨fun x c u w => b66g_cform_lin R t C x c u w, fun x => (b66g_cform_res R t S C hmero hlaw x).1⟩

/-- Order of a retained coefficient at the own chart of a fibre point. -/
def b66g_ord (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (q : b66g_Coeff R)
    (y : rf8_fibre R.C t) : ℤ :=
  (meromorphicOrderAt (b66g_coef R t q y.val) (R.atlas.A y.val y.val).2).untop₀

theorem b66g_coef_order_ne_top' (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (hq0 : q ≠ 0)
    (y : rf8_fibre R.C t) :
    meromorphicOrderAt (b66g_coef R t q y.val) (R.atlas.A y.val y.val).2 ≠ ⊤ := by
  have h := b66g_coef_order_ne_top R t hq hq0 y.val.2
  rwa [← b66g_fibre_val R t y] at h

theorem b66g_coef_analytic' (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (y : rf8_fibre R.C t) :
    AnalyticAt ℂ (b66g_coef R t q y.val) (R.atlas.A y.val y.val).2 := by
  have h := b66g_coef_analytic R t hq y.val.2
  rwa [← b66g_fibre_val R t y] at h

theorem b66g_ord_eq (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (hq0 : q ≠ 0)
    (y : rf8_fibre R.C t) :
    meromorphicOrderAt (b66g_coef R t q y.val) (R.atlas.A y.val y.val).2 =
      (b66g_ord R t q y : WithTop ℤ) :=
  (WithTop.coe_untop₀_of_ne_top (b66g_coef_order_ne_top' R t hq hq0 y)).symm

theorem b66g_ord_nonneg (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {m : ℕ} {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (hq0 : q ≠ 0)
    (y : rf8_fibre R.C t) : 0 ≤ b66g_ord R t q y := by
  have h := (b66g_coef_analytic' R t hq y).meromorphicOrderAt_nonneg
  rw [b66g_ord_eq R t hq hq0 y] at h
  exact_mod_cast h

theorem b66g_order_bound (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t 2) (hq0 : q ≠ 0) (y₁ : rf8_fibre R.C t) :
    b66g_ord R t q y₁ ≤ 4 * (Module.finrank ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) : ℤ) - 4 := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  obtain ⟨q₀, hq₀, hq₀0⟩ := b66g_form_exists R t
  obtain ⟨hqa₀, hql₀, _⟩ := b66g_forms_spec R t 1 hq₀
  obtain ⟨hqa, hql, _⟩ := b66g_forms_spec R t 2 hq
  obtain ⟨T, hT⟩ := b66g_form_zeros_finite R t hq₀ hq₀0
  have hnz : ∀ a x, x ∉ T → (t, x) ∈ (R.atlas.A a).source → q₀ a x ≠ 0 := by
    intro a x hx hax hz
    exact hx (hT x ((b66g_form_zero_iff R t hq₀ a (b66g_pt R t x) hax).mp hz))
  set C : b66k_Index R → ℂ → ℂ := fun a z => b66g_coef R t q a z / b66g_coef R t q₀ a z
  have hlawC : ∀ a b x, x ∉ T → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      C a (R.atlas.A a (t, x)).2 = b66k_vertical R t a b x * C b (R.atlas.A b (t, x)).2 := by
    intro a b x hx ha hb
    simp only [C, b66g_coef]
    rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t b x hb).2,
      hql a b x ha hb, hql₀ a b x ha hb, pow_one]
    have h1 := hnz b x hx hb
    have h2 := b66g_vertical_ne R t a b x ha hb
    field_simp
  have hlaw₀ : ∀ a b x, x ∉ (∅ : Finset R.C) → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      b66g_coef R t q₀ a (R.atlas.A a (t, x)).2 =
        b66k_vertical R t a b x * b66g_coef R t q₀ b (R.atlas.A b (t, x)).2 := by
    intro a b x _ ha hb
    simp only [b66g_coef]
    rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t b x hb).2,
      hql₀ a b x ha hb, pow_one]
  have hmeroC : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (C a) z := fun a z hz =>
    (hqa a z hz).meromorphicAt.div (hqa₀ a z hz).meromorphicAt
  have hmero₀ : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (b66g_coef R t q₀ a) z :=
    fun a z hz => (hqa₀ a z hz).meromorphicAt
  let wC : b4c_MeroForm ℂ (rf8_fibre R.C t) hE :=
    ⟨b66g_cform R t C, b66g_cform_mero R t T C hmeroC hlawC⟩
  let w₀ : b4c_MeroForm ℂ (rf8_fibre R.C t) hE :=
    ⟨b66g_cform R t (b66g_coef R t q₀), b66g_cform_mero R t ∅ _ hmero₀ hlaw₀⟩
  have hordC : ∀ y, b4c_ordForm (hE := hE) (wC : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ) y =
      b66g_ord R t q y - b66g_ord R t q₀ y := by
    intro y
    change (meromorphicOrderAt (HurwitzPrymRR_loc hE (b66g_cform R t C) y) 0).untop₀ = _
    rw [b66g_cform_order R t T C hlawC y]
    simp only [C]
    rw [fun_meromorphicOrderAt_div (b66g_coef_analytic' R t hq y).meromorphicAt
      (b66g_coef_analytic' R t hq₀ y).meromorphicAt,
      b66g_ord_eq R t hq hq0 y, b66g_ord_eq R t hq₀ hq₀0 y]
    exact WithTop.untop₀_coe (b66g_ord R t q y - b66g_ord R t q₀ y)
  have hord₀ : ∀ y, b4c_ordForm (hE := hE) (w₀ : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ) y =
      b66g_ord R t q₀ y := by
    intro y
    change (meromorphicOrderAt (HurwitzPrymRR_loc hE (b66g_cform R t (b66g_coef R t q₀)) y) 0).untop₀ = _
    rw [b66g_cform_order R t ∅ _ hlaw₀ y]
    rfl
  have hfin : ∀ (w : b4c_MeroForm ℂ (rf8_fibre R.C t) hE) (y : rf8_fibre R.C t),
      meromorphicOrderAt (HurwitzPrymRR_loc hE w y) 0 ≠ ⊤ →
      (w : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ) ≠ 0 := by
    intro w y hy h
    apply hy
    rw [h]
    exact meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ => rfl)
  have hgC : meromorphicOrderAt (HurwitzPrymRR_loc hE wC y₁) 0 ≠ ⊤ := by
    change meromorphicOrderAt (HurwitzPrymRR_loc hE (b66g_cform R t C) y₁) 0 ≠ ⊤
    rw [b66g_cform_order R t T C hlawC y₁]
    simp only [C]
    rw [fun_meromorphicOrderAt_div (b66g_coef_analytic' R t hq y₁).meromorphicAt
      (b66g_coef_analytic' R t hq₀ y₁).meromorphicAt,
      b66g_ord_eq R t hq hq0 y₁, b66g_ord_eq R t hq₀ hq₀0 y₁]
    exact WithTop.coe_ne_top (a := b66g_ord R t q y₁ - b66g_ord R t q₀ y₁)
  have hg₀ : meromorphicOrderAt (HurwitzPrymRR_loc hE w₀ y₁) 0 ≠ ⊤ := by
    change meromorphicOrderAt (HurwitzPrymRR_loc hE (b66g_cform R t (b66g_coef R t q₀)) y₁) 0 ≠ ⊤
    rw [b66g_cform_order R t ∅ _ hlaw₀ y₁, b66g_ord_eq R t hq₀ hq₀0 y₁]
    exact WithTop.coe_ne_top
  have hdC := b4c_deg_canonical hE wC (hfin wC y₁ hgC) ⟨y₁, hgC⟩
  have hd₀ := b4c_deg_canonical hE w₀ (hfin w₀ y₁ hg₀) ⟨y₁, hg₀⟩
  have hsC := b4c_meroForm_orderSupport_finite hE wC
  have hs₀ := b4c_meroForm_orderSupport_finite hE w₀
  set F : Finset (rf8_fibre R.C t) := hsC.toFinset ∪ hs₀.toFinset ∪ {y₁}
  have hFC : Function.support (b4c_ordForm (hE := hE)
      (wC : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ)) ⊆ F := fun y hy =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
      ((Set.Finite.mem_toFinset hsC).mpr hy)))
  have hF₀ : Function.support (b4c_ordForm (hE := hE)
      (w₀ : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ)) ⊆ F := fun y hy =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
      ((Set.Finite.mem_toFinset hs₀).mpr hy)))
  rw [b66g_deg_eq_sum R t _ hsC F hFC] at hdC
  rw [b66g_deg_eq_sum R t _ hs₀ F hF₀] at hd₀
  simp only [hordC] at hdC
  simp only [hord₀] at hd₀
  have hsum : ∑ y ∈ F, b66g_ord R t q y =
      4 * (Module.finrank ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) : ℤ) - 4 := by
    have := congrArg₂ (· + ·) hdC hd₀
    simp only [← Finset.sum_add_distrib, sub_add_cancel] at this
    rw [this]
    ring
  rw [← hsum]
  exact Finset.single_le_sum (fun y _ => b66g_ord_nonneg R t hq hq0 y)
    (Finset.mem_union_right _ (Finset.mem_singleton_self y₁))

/-- Laurent jet functionals of quadratic differentials at a fibre point. -/
def b66g_jet (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (y₁ : rf8_fibre R.C t)
    (N : ℕ) : b66g_forms R t 2 →ₗ[ℂ] (Fin N → ℂ) where
  toFun q k := TauCeti.Contour.residue (fun z => b66g_coef R t q.val y₁.val z /
    (z - (R.atlas.A y₁.val y₁.val).2) ^ ((k : ℕ) + 1)) (R.atlas.A y₁.val y₁.val).2
  map_add' q r := by
    funext k
    have hq := (b66g_coef_analytic' R t q.property y₁).meromorphicAt
    have hr := (b66g_coef_analytic' R t r.property y₁).meromorphicAt
    have hp : MeromorphicAt (fun z : ℂ => (z - (R.atlas.A y₁.val y₁.val).2) ^ ((k : ℕ) + 1))
        (R.atlas.A y₁.val y₁.val).2 := by fun_prop
    have h1 : MeromorphicAt (fun z => b66g_coef R t q.val y₁.val z /
        (z - (R.atlas.A y₁.val y₁.val).2) ^ ((k : ℕ) + 1)) (R.atlas.A y₁.val y₁.val).2 := hq.div hp
    have h2 : MeromorphicAt (fun z => b66g_coef R t r.val y₁.val z /
        (z - (R.atlas.A y₁.val y₁.val).2) ^ ((k : ℕ) + 1)) (R.atlas.A y₁.val y₁.val).2 := hr.div hp
    simp only [Pi.add_apply]
    rw [← TauCeti.Contour.residue_add h1 h2]
    congr 1
    funext z
    simp only [b66g_coef, Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' c q := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← TauCeti.Contour.residue_const_mul]
    congr 1
    funext z
    simp only [b66g_coef, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem b66g_jet_injective (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (y₁ : rf8_fibre R.C t) :
    Function.Injective (b66g_jet R t y₁
      ((4 * (Module.finrank ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) : ℤ) - 4).toNat + 1)) := by
  set M : ℤ := 4 * (Module.finrank ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) : ℤ) - 4
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  by_contra hq0
  have hq0' : q.val ≠ 0 := fun h => hq0 (Subtype.ext h)
  have han := b66g_coef_analytic' R t q.property y₁
  have hder : ∀ i < M.toNat + 1, iteratedDeriv i (b66g_coef R t q.val y₁.val)
      (R.atlas.A y₁.val y₁.val).2 = 0 := by
    intro i hi
    have h := congrFun hq ⟨i, hi⟩
    change TauCeti.Contour.residue (fun z => b66g_coef R t q.val y₁.val z /
      (z - (R.atlas.A y₁.val y₁.val).2) ^ (i + 1)) (R.atlas.A y₁.val y₁.val).2 = 0 at h
    rw [TauCeti.Contour.residue_div_sub_pow_of_analyticAt han i] at h
    exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast Nat.factorial_ne_zero i)
  have hle := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).mpr hder
  have hbound := b66g_order_bound R t q.property hq0' y₁
  have hord := b66g_ord_eq R t q.property hq0' y₁
  rw [han.meromorphicOrderAt_eq] at hord
  have hfin : analyticOrderAt (b66g_coef R t q.val y₁.val) (R.atlas.A y₁.val y₁.val).2 ≠ ⊤ := by
    intro htop
    rw [htop] at hord
    exact WithTop.top_ne_coe hord
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn] at hle hord
  have hn' : (n : ℤ) = b66g_ord R t q.val y₁ := by
    have : ((n : ℕ∞).map (Nat.cast : ℕ → ℤ)) = ((n : ℤ) : WithTop ℤ) := rfl
    rw [this] at hord
    exact_mod_cast hord
  have : M.toNat + 1 ≤ n := by exact_mod_cast hle
  omega

theorem b66g_forms_two_finite (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) :
    Module.Finite ℂ (b66g_forms R t 2) := by
  obtain ⟨y⟩ : Nonempty (rf8_fibre R.C t) := inferInstance
  exact Module.Finite.of_injective _ (b66g_jet_injective R t y)

end B66gOrders
section B66gPrincipalCocycles

theorem b66g_boundary_cocycle (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (v : b66k_Index R → ℂ → ℂ) (a b c : b66k_Index R) (x : R.C)
    (ha : (t, x) ∈ (R.atlas.A a).source) (hb : (t, x) ∈ (R.atlas.A b).source)
    (hc : (t, x) ∈ (R.atlas.A c).source) :
    b66k_boundary R t v a c x =
      b66k_boundary R t v b c x + b66k_vertical R t b c x * b66k_boundary R t v a b x := by
  simp only [b66k_boundary, ite_eq_left (show (t, x) ∈ (R.atlas.A a).source ∩
      (R.atlas.A c).source from ⟨ha, hc⟩), ite_eq_left (show (t, x) ∈ (R.atlas.A b).source ∩
      (R.atlas.A c).source from ⟨hb, hc⟩), ite_eq_left (show (t, x) ∈ (R.atlas.A a).source ∩
      (R.atlas.A b).source from ⟨ha, hb⟩)]
  rw [b66g_vertical_comp R t a b c x ha hb hc]
  ring

theorem b66g_inv_point (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) (w : ℂ) (hw : w ∈ b66k_domain R t a) :
    (t, ((R.atlas.A a).symm (t.val, w)).2) ∈ (R.atlas.A a).source ∧
      R.atlas.A a (t, ((R.atlas.A a).symm (t.val, w)).2) = (t.val, w) := by
  rw [b66k_inverse_slice R t a w hw]
  exact ⟨(R.atlas.A a).map_target hw, (R.atlas.A a).right_inv hw⟩

theorem b66g_vertical_eq_D (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a b : b66k_Index R) (w : ℂ) (hw : w ∈ b66k_domain R t a) :
    b66k_vertical R t a b ((R.atlas.A a).symm (t.val, w)).2 =
      fderiv ℂ (b66k_transition R a b) (t.val, w) (0, 1) := by
  unfold b66k_vertical
  rw [(b66g_inv_point R t a w hw).2]

theorem b66g_trans_point (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a b : b66k_Index R) (w : ℂ) (hw : w ∈ b66k_domain R t a) :
    b66k_transition R a b (t.val, w) = (R.atlas.A b (t, ((R.atlas.A a).symm (t.val, w)).2)).2 := by
  unfold b66k_transition
  rw [b66k_inverse_slice R t a w hw]

theorem b66g_trans_inv (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a b : b66k_Index R) (w : ℂ) (hw : w ∈ b66k_domain R t a)
    (hb : (t, ((R.atlas.A a).symm (t.val, w)).2) ∈ (R.atlas.A b).source) :
    b66k_transition R a b (t.val, w) ∈ b66k_domain R t b ∧
    ((R.atlas.A b).symm (t.val, b66k_transition R a b (t.val, w))).2 =
      ((R.atlas.A a).symm (t.val, w)).2 := by
  rw [b66g_trans_point R t a b w hw]
  set x := ((R.atlas.A a).symm (t.val, w)).2
  refine ⟨?_, (b66g_chart_slice R t b x hb).2⟩
  change (t.val, (R.atlas.A b (t, x)).2) ∈ (R.atlas.A b).target
  rw [← (b66g_chart_slice R t b x hb).1]
  exact (R.atlas.A b).map_source hb

theorem b66g_polar_analytic {M : ℕ} (cf : Fin M → ℂ) (w₀ z : ℂ) (h : z ≠ w₀) :
    AnalyticAt ℂ (fun w => ∑ k : Fin M, cf k / (w - w₀) ^ (k.val + 1)) z := by
  apply Finset.analyticAt_fun_sum
  intro k _
  exact analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow _)
    (pow_ne_zero _ (sub_ne_zero.mpr h))

theorem b66g_polar_mero {M : ℕ} (cf : Fin M → ℂ) (w₀ z : ℂ) :
    MeromorphicAt (fun w => ∑ k : Fin M, cf k / (w - w₀) ^ (k.val + 1)) z := by
  apply MeromorphicAt.fun_sum
  intro k _
  exact (MeromorphicAt.const _ z).div
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.pow _)

theorem b66g_G_law (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (f : ℂ → ℂ)
    (a b c : b66k_Index R) (w : ℂ) (hw : w ∈ b66k_domain R t a)
    (ha : (t, ((R.atlas.A a).symm (t.val, w)).2) ∈ (R.atlas.A a).source)
    (hb : (t, ((R.atlas.A a).symm (t.val, w)).2) ∈ (R.atlas.A b).source)
    (hc : (t, ((R.atlas.A a).symm (t.val, w)).2) ∈ (R.atlas.A c).source) :
    fderiv ℂ (b66k_transition R a b) (t.val, w) (0, 1) *
      (f (b66k_transition R a c (t.val, w)) / fderiv ℂ (b66k_transition R a c) (t.val, w) (0, 1)) =
    f (b66k_transition R b c (t.val, b66k_transition R a b (t.val, w))) /
      fderiv ℂ (b66k_transition R b c) (t.val, b66k_transition R a b (t.val, w)) (0, 1) := by
  set x := ((R.atlas.A a).symm (t.val, w)).2
  obtain ⟨hTd, hTx⟩ := b66g_trans_inv R t a b w hw hb
  have e1 : b66k_transition R b c (t.val, b66k_transition R a b (t.val, w)) =
      b66k_transition R a c (t.val, w) := by
    rw [b66g_trans_point R t b c _ hTd, hTx, ← b66g_trans_point R t a c w hw]
  have e2 : fderiv ℂ (b66k_transition R b c) (t.val, b66k_transition R a b (t.val, w)) (0, 1) =
      b66k_vertical R t b c x := by
    rw [← b66g_vertical_eq_D R t b c _ hTd, hTx]
  rw [e1, e2, ← b66g_vertical_eq_D R t a b w hw, ← b66g_vertical_eq_D R t a c w hw,
    b66g_vertical_comp R t a b c x ha hb hc]
  have hab := b66g_vertical_ne R t a b x ha hb
  have hbc := b66g_vertical_ne R t b c x hb hc
  field_simp
  ring

theorem b66g_boundary_near (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (F : b66k_Index R → ℂ → ℂ) (a b : b66k_Index R) (z : ℂ)
    (hz : z ∈ b66k_refinementDomain R t 1 a b) :
    ∀ᶠ w in 𝓝 z, b66k_boundary R t F a b ((R.atlas.A a).symm (t.val, w)).2 =
      fderiv ℂ (b66k_transition R a b) (t.val, w) (0, 1) * F a w -
        F b (b66k_transition R a b (t.val, w)) := by
  filter_upwards [b66g_overlap_eventually R t a b z hz] with w ⟨hmem, h1, h2⟩
  simp only [b66k_boundary, ite_eq_left hmem]
  rw [h1, h2]
  unfold b66k_vertical
  rw [h1]

theorem b66g_piecewise_mem (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (x₁ : R.C)
    (G v ρ : b66k_Index R → ℂ → ℂ)
    (hG : ∀ a b w, w ∈ b66k_domain R t a →
      (t, ((R.atlas.A a).symm (t.val, w)).2) ∈ (R.atlas.A a).source →
      (t, ((R.atlas.A a).symm (t.val, w)).2) ∈ (R.atlas.A b).source →
      (t, ((R.atlas.A a).symm (t.val, w)).2) ∈ (R.atlas.A (t, x₁)).source →
      fderiv ℂ (b66k_transition R a b) (t.val, w) (0, 1) * G a w =
        G b (b66k_transition R a b (t.val, w)))
    (hv : ∀ a, (t, x₁) ∈ (R.atlas.A a).source →
      ∀ᶠ w in 𝓝[≠] (R.atlas.A a (t, x₁)).2, v a w = G a w - ρ a w)
    (hρ : ∀ a, (t, x₁) ∈ (R.atlas.A a).source → AnalyticAt ℂ (ρ a) (R.atlas.A a (t, x₁)).2)
    (hva : ∀ a z, z ∈ b66k_domain R t a → ((R.atlas.A a).symm (t.val, z)).2 ≠ x₁ →
      AnalyticAt ℂ (v a) z) :
    (fun a b x => if x = x₁ then b66k_boundary R t (fun a w => -ρ a w) a b x
      else b66k_boundary R t v a b x) ∈
      b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t) := by
  set u : b66k_Cochain R := fun a b x => if x = x₁ then b66k_boundary R t (fun a w => -ρ a w) a b x
      else b66k_boundary R t v a b x
  have hc₁ : (t, x₁) ∈ (R.atlas.A (t, x₁)).source := (R.atlas.hA _).1
  refine Submodule.mem_inf.mpr ⟨Submodule.subset_span ⟨fun a b z hz => ?_, fun a b x hx => ?_⟩, ?_⟩
  · -- analyticity on the refinement domain
    set x := ((R.atlas.A a).symm (t.val, z)).2
    obtain ⟨hTm, hTd, hTa, hDa⟩ := b66g_transition_mem R t a b z hz
    have hxa : (t, x) ∈ (R.atlas.A a).source := (b66g_inv_point R t a z hz.1).1
    have hxb : (t, x) ∈ (R.atlas.A b).source := by
      have := hz.2
      rwa [one_smul] at this
    have hza : (R.atlas.A a (t, x)).2 = z := by rw [(b66g_inv_point R t a z hz.1).2]
    have hTz : b66k_transition R a b (t.val, z) = (R.atlas.A b (t, x)).2 :=
      b66g_trans_point R t a b z hz.1
    have hopen : IsOpen (b66k_domain R t a) :=
      (R.atlas.A a).open_target.preimage (continuous_const.prodMk continuous_id)
    have hxcont : ContinuousAt (fun w => ((R.atlas.A a).symm (t.val, w)).2) z :=
      continuous_snd.continuousAt.comp (((R.atlas.A a).continuousAt_symm hz.1).comp
        (continuous_const.prodMk continuous_id).continuousAt)
    -- injectivity of the chart coordinate near z
    have hinj : ∀ᶠ w in 𝓝 z, ((R.atlas.A a).symm (t.val, w)).2 = x → w = z := by
      filter_upwards [hopen.mem_nhds hz.1] with w hw hwx
      have h1 := (b66g_inv_point R t a w hw).2
      rw [hwx] at h1
      exact (congrArg Prod.snd h1).symm.trans hza
    by_cases hx1 : x = x₁
    · have ha1 : (t, x₁) ∈ (R.atlas.A a).source := hx1 ▸ hxa
      have hb1 : (t, x₁) ∈ (R.atlas.A b).source := hx1 ▸ hxb
      have hza1 : (R.atlas.A a (t, x₁)).2 = z := hx1 ▸ hza
      have hTz1 : b66k_transition R a b (t.val, z) = (R.atlas.A b (t, x₁)).2 := hx1 ▸ hTz
      have hρa := hρ a ha1
      rw [hza1] at hρa
      have hρb := hρ b hb1
      rw [← hTz1] at hρb
      have hcomp : AnalyticAt ℂ (fun w => ρ b (b66k_transition R a b (t.val, w))) z :=
        AnalyticAt.comp (f := fun w => b66k_transition R a b (t.val, w)) hρb hTa
      have hK : AnalyticAt ℂ (fun w => -(fderiv ℂ (b66k_transition R a b) (t.val, w) (0, 1) *
          ρ a w) + ρ b (b66k_transition R a b (t.val, w))) z :=
        (hDa.mul hρa).neg.add hcomp
      apply hK.congr
      -- the transition tends to its value, avoiding it off z
      have hTcont : ContinuousAt (fun w => b66k_transition R a b (t.val, w)) z := hTa.continuousAt
      have hTinj : ∀ᶠ w in 𝓝 z, b66k_transition R a b (t.val, w) =
          (R.atlas.A b (t, x₁)).2 → w = z := by
        filter_upwards [b66g_overlap_eventually R t a b z hz, hinj] with w ⟨hmem, _, h2⟩ hi hT
        apply hi
        rw [← h2] at hT
        rw [hx1]
        have hpar1 := b66g_chart_slice R t b _ hmem.2
        have hpar2 := b66g_chart_slice R t b x₁ hb1
        have := (R.atlas.A b).injOn hmem.2 hb1 (by rw [hpar1.1, hpar2.1, hT])
        exact congrArg Prod.snd this
      have hvb := hv b hb1
      have htend : Tendsto (fun w => b66k_transition R a b (t.val, w)) (𝓝[≠] z)
          (𝓝[≠] (R.atlas.A b (t, x₁)).2) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · rw [← hTz1]
          exact hTcont.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [nhdsWithin_le_nhds hTinj, self_mem_nhdsWithin] with w h1 h2
          exact fun h => h2 (h1 h)
      have hva1 := hv a ha1
      rw [hza1] at hva1
      have hcmem : ∀ᶠ w in 𝓝 z, (t, ((R.atlas.A a).symm (t.val, w)).2) ∈
          (R.atlas.A (t, x₁)).source := by
        have hO : IsOpen {y : R.C | (t, y) ∈ (R.atlas.A (t, x₁)).source} :=
          (R.atlas.A (t, x₁)).open_source.preimage (continuous_const.prodMk continuous_id)
        refine hxcont.eventually (hO.mem_nhds ?_)
        change (t, x) ∈ (R.atlas.A (t, x₁)).source
        rw [hx1]
        exact hc₁
      filter_upwards [b66g_boundary_near R t v a b z hz,
        b66g_boundary_near R t (fun a w => -ρ a w) a b z hz, hcmem, hinj,
        b66g_overlap_eventually R t a b z hz, hopen.mem_nhds hz.1,
        eventually_nhdsWithin_iff.mp hva1, eventually_nhdsWithin_iff.mp (htend.eventually hvb)]
        with w hbv hbρ hwc hwi ⟨hmem, _, _⟩ hwd hva' hvb'
      by_cases hwz : w = z
      · rw [hwz] at hbρ ⊢
        have hx1' : ((R.atlas.A a).symm (t.val, z)).2 = x₁ := hx1
        simp only [u, ite_eq_left hx1']
        rw [hbρ]
        ring
      · have hne : ((R.atlas.A a).symm (t.val, w)).2 ≠ x₁ := fun h => hwz (hwi (h.trans hx1.symm))
        simp only [u, ite_eq_right hne]
        rw [hbv, hva' hwz, hvb' hwz]
        have hGl := hG a b w hwd hmem.1 hmem.2 hwc
        linear_combination -hGl
    · have hxc : ∀ᶠ w in 𝓝 z, ((R.atlas.A a).symm (t.val, w)).2 ≠ x₁ :=
        hxcont.eventually (isOpen_compl_singleton.mem_nhds hx1)
      have hvb : AnalyticAt ℂ (v b) (b66k_transition R a b (t.val, z)) := by
        apply hva b _ hTd
        rw [(b66g_trans_inv R t a b z hz.1 hxb).2]
        exact hx1
      have hK : AnalyticAt ℂ (fun w => fderiv ℂ (b66k_transition R a b) (t.val, w) (0, 1) *
          v a w - v b (b66k_transition R a b (t.val, w))) z :=
        (hDa.mul (hva a z hz.1 hx1)).sub
          (AnalyticAt.comp (f := fun w => b66k_transition R a b (t.val, w)) hvb hTa)
      apply hK.congr
      filter_upwards [b66g_boundary_near R t v a b z hz, hxc] with w hbv hne
      simp only [u, ite_eq_right hne]
      rw [hbv]
  · simp only [u]
    split_ifs <;> simp [b66k_boundary, hx]
  · rw [LinearMap.mem_ker]
    funext a b c x
    simp only [b66k_differential, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with hm
    · obtain ⟨⟨ha, hb⟩, hc⟩ := hm
      simp only [u]
      split_ifs
      · rw [b66g_boundary_cocycle R t _ a b c x ha hb hc]
        ring
      · rw [b66g_boundary_cocycle R t _ a b c x ha hb hc]
        ring
    · rfl

theorem b66g_trans_self (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (c : b66k_Index R) (w : ℂ) (hw : w ∈ b66k_domain R t c) :
    b66k_transition R c c (t.val, w) = w ∧
      fderiv ℂ (b66k_transition R c c) (t.val, w) (0, 1) = 1 := by
  have hp := b66g_inv_point R t c w hw
  refine ⟨?_, ?_⟩
  · rw [b66g_trans_point R t c c w hw, hp.2]
  · rw [← b66g_vertical_eq_D R t c c w hw]
    exact b66g_vertical_self R t c _ hp.1

theorem b66g_principal_cocycle (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (x₁ : R.C)
    (N : ℕ) (α : Fin N → ℂ) :
    ∃ (u : b66k_Cochain R)
      (_ : u ∈ b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t))
      (v : b66k_Index R → ℂ → ℂ),
      (∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z) ∧
      (∀ a z, z ∈ b66k_domain R t a →
        ((R.atlas.A a).symm (t.val, z)).2 ∉ ({x₁} : Finset R.C) → AnalyticAt ℂ (v a) z) ∧
      (∀ a b x, x ∉ ({x₁} : Finset R.C) → (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A b).source → u a b x = b66k_boundary R t v a b x) ∧
      ∀ q : b66g_forms R t 2, b66g_residueSum R t {x₁} v q.val =
        ∑ k, α k * b66g_jet R t (b66g_pt R t x₁) N q k := by
  set c : b66k_Index R := (t, x₁)
  have hc : (t, x₁) ∈ (R.atlas.A c).source := (R.atlas.hA c).1
  set z₁ := (R.atlas.A c (t, x₁)).2
  set ξ : ℂ → ℂ := fun z => ∑ k : Fin N, α k / (z - z₁) ^ (k.val + 1)
  set G : b66k_Index R → ℂ → ℂ := fun a w =>
    ξ (b66k_transition R a c (t.val, w)) / fderiv ℂ (b66k_transition R a c) (t.val, w) (0, 1)
  have hGm : ∀ a, (t, x₁) ∈ (R.atlas.A a).source → MeromorphicAt (G a) (R.atlas.A a (t, x₁)).2 := by
    intro a ha
    have hz := b66g_refinement_point R t 1 a c x₁ ha (by rwa [one_smul])
    obtain ⟨_, _, hT, hD⟩ := b66g_transition_mem R t a c _ hz
    exact ((b66g_polar_mero α z₁ _).comp_analyticAt hT).div hD.meromorphicAt
  have hpp : ∀ a, ∃ (M : ℕ) (cf : Fin M → ℂ) (ρ : ℂ → ℂ), (t, x₁) ∈ (R.atlas.A a).source →
      AnalyticAt ℂ ρ (R.atlas.A a (t, x₁)).2 ∧ ∀ᶠ w in 𝓝[≠] (R.atlas.A a (t, x₁)).2,
        G a w = ρ w + ∑ k : Fin M, cf k / (w - (R.atlas.A a (t, x₁)).2) ^ (k.val + 1) := by
    intro a
    by_cases ha : (t, x₁) ∈ (R.atlas.A a).source
    · obtain ⟨M, cf, ρ, h1, h2⟩ := b66g_principal_part (hGm a ha)
      exact ⟨M, cf, ρ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, Fin.elim0, 0, fun h => absurd h ha⟩
  choose M cf ρ hρ using hpp
  set v : b66k_Index R → ℂ → ℂ := fun a w => if (t, x₁) ∈ (R.atlas.A a).source then
    ∑ k : Fin (M a), cf a k / (w - (R.atlas.A a (t, x₁)).2) ^ (k.val + 1) else 0
  have hvG : ∀ a, (t, x₁) ∈ (R.atlas.A a).source →
      ∀ᶠ w in 𝓝[≠] (R.atlas.A a (t, x₁)).2, v a w = G a w - ρ a w := by
    intro a ha
    filter_upwards [(hρ a ha).2] with w hw
    simp only [v, ite_eq_left ha]
    rw [hw]
    ring
  have hva : ∀ a z, z ∈ b66k_domain R t a → ((R.atlas.A a).symm (t.val, z)).2 ≠ x₁ →
      AnalyticAt ℂ (v a) z := by
    intro a z hz hne
    by_cases ha : (t, x₁) ∈ (R.atlas.A a).source
    · simp only [v, ite_eq_left ha]
      apply b66g_polar_analytic
      intro hzeq
      apply hne
      rw [hzeq]
      exact (b66g_chart_slice R t a x₁ ha).2
    · simp only [v, ite_eq_right ha]
      exact analyticAt_const
  have hGlaw : ∀ a b w, w ∈ b66k_domain R t a →
      (t, ((R.atlas.A a).symm (t.val, w)).2) ∈ (R.atlas.A a).source →
      (t, ((R.atlas.A a).symm (t.val, w)).2) ∈ (R.atlas.A b).source →
      (t, ((R.atlas.A a).symm (t.val, w)).2) ∈ (R.atlas.A (t, x₁)).source →
      fderiv ℂ (b66k_transition R a b) (t.val, w) (0, 1) * G a w =
        G b (b66k_transition R a b (t.val, w)) :=
    fun a b w hw ha hb hc => b66g_G_law R t ξ a b c w hw ha hb hc
  refine ⟨_, b66g_piecewise_mem R t x₁ G v ρ hGlaw hvG (fun a ha => (hρ a ha).1) hva, v,
    fun a z hz => ?_, fun a z hz hS => hva a z hz (fun h => hS (Finset.mem_singleton.mpr h)),
    fun a b x hx _ _ => ?_, fun q => ?_⟩
  · by_cases ha : (t, x₁) ∈ (R.atlas.A a).source
    · simp only [v, ite_eq_left ha]
      exact b66g_polar_mero _ _ _
    · simp only [v, ite_eq_right ha]
      exact MeromorphicAt.const 0 z
  · have hx' : x ≠ x₁ := fun h => hx (Finset.mem_singleton.mpr h)
    simp only [ite_eq_right hx']
  · set Q : ℂ → ℂ := fun z => q.val c ((R.atlas.A c).symm (t.val, z)).2
    have hQ : AnalyticAt ℂ Q z₁ := b66g_coef_analytic R t q.property x₁
    have hdom : z₁ ∈ b66k_domain R t c := b66g_own_domain R t x₁
    have hopen : IsOpen (b66k_domain R t c) :=
      (R.atlas.A c).open_target.preimage (continuous_const.prodMk continuous_id)
    have hρc := (hρ c hc).1
    have hev : (fun z => v c z * Q z) =ᶠ[𝓝[≠] z₁] fun z => ξ z * Q z - ρ c z * Q z := by
      filter_upwards [hvG c hc, nhdsWithin_le_nhds (hopen.mem_nhds hdom)] with w h1 h2
      rw [h1]
      have hs := b66g_trans_self R t c w h2
      simp only [G, hs.1, hs.2, div_one]
      ring
    have hm1 : MeromorphicAt (fun z => ξ z * Q z) z₁ :=
      (b66g_polar_mero α z₁ z₁).mul hQ.meromorphicAt
    have hm2 : MeromorphicAt (fun z => ρ c z * Q z) z₁ := (hρc.mul hQ).meromorphicAt
    rw [show b66g_residueSum R t {x₁} v q.val = TauCeti.Contour.residue
      (fun z => v c z * Q z) z₁ from Finset.sum_singleton _ _,
      TauCeti.Contour.residue_congr_nhdsNE hev,
      show (fun z => ξ z * Q z - ρ c z * Q z) = (fun z => ξ z * Q z) - (fun z => ρ c z * Q z)
        from rfl, TauCeti.Contour.residue_sub hm1 hm2,
      TauCeti.Contour.residue_eq_zero_of_analyticAt (f := fun z => ρ c z * Q z) (hρc.mul hQ),
      sub_zero]
    have hξQ : (fun z => ξ z * Q z) =
        ∑ k : Fin N, fun z => α k * (Q z / (z - z₁) ^ (k.val + 1)) := by
      funext z
      simp only [ξ, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hmk : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        MeromorphicAt (fun z => α k * (Q z / (z - z₁) ^ (k.val + 1))) z₁ := fun k _ =>
      (MeromorphicAt.const _ z₁).mul (hQ.meromorphicAt.div
        ((analyticAt_id.sub analyticAt_const).meromorphicAt.pow _))
    rw [hξQ, TauCeti.Contour.residue_sum _ hmk]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TauCeti.Contour.residue_const_mul]
    rfl

theorem b66g_serre_surjective (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (E : b66k_cechH1 R t →ₗ[ℂ] Module.Dual ℂ (b66g_forms R t 2))
    (hE : ∀ (u : b66k_Cochain R)
      (_hu : u ∈ b66k_holomorphicCochains R t ⊓ LinearMap.ker (b66k_differential R t))
      (c : b66k_cechH1 R t) (_hc : c.val = (b66k_boundaries R t).mkQ u)
      (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
      (_hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (v a) z)
      (_hreg : ∀ a z, z ∈ b66k_domain R t a →
        ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
      (_hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
        (t, x) ∈ (R.atlas.A b).source →
        u a b x = b66k_boundary R t v a b x) (q : b66g_forms R t 2),
      E c q = b66g_residueSum R t S v q.val) :
    Function.Surjective E := by
  intro lam
  obtain ⟨y₁⟩ : Nonempty (rf8_fibre R.C t) := inferInstance
  set x₁ := y₁.val.2
  set N := (4 * (Module.finrank ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) : ℤ) - 4).toNat + 1
  have hJ := b66g_jet_injective R t (b66g_pt R t x₁)
  obtain ⟨μ, hμ⟩ := LinearMap.dualMap_surjective_of_injective hJ lam
  set α : Fin N → ℂ := fun k => μ (fun j => if k = j then 1 else 0)
  obtain ⟨u, hu, v, hmero, hreg, hv, hres⟩ := b66g_principal_cocycle R t x₁ N α
  refine ⟨⟨(b66k_boundaries R t).mkQ u, Submodule.mem_map_of_mem hu⟩, ?_⟩
  apply LinearMap.ext
  intro q
  rw [hE u hu _ rfl {x₁} v hmero hreg hv q, hres q, ← hμ, LinearMap.dualMap_apply,
    LinearMap.pi_apply_eq_sum_univ μ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul]
  ring

end B66gPrincipalCocycles

end HodgeLean.Foundations.Program
