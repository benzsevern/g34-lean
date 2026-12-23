module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part12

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

section RiemannRochAnaMeromorphicDifferential
set_option backward.isDefEq.respectTransparency false
attribute [local instance] b3Forms_isManifold_real

/-- The value of a pulled-back holomorphic form is its target coefficient times the coordinate derivative. -/
lemma RiemannRochEichler_pullback_evaluation
    (hE : Module.finrank ℂ E = 1) (f : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (w : b3_HolForm E C) (p : C) :
    RiemannRochEichler_eval hE p (b4c_formPullbackEnd f hf w) =
      HurwitzPrymRR_loc hE w (f p) 0 *
        deriv (b4cov_transport hE hE (b4cov_expr E E f p (f p))
          (extChartAt 𝓘(ℂ, E) p p)) 0 := by
  have h := (RiemannRochEichler_graph_loc hE (fun _ ↦ w.1) (fun _ ↦ w.property.2)
    f hf p (f p) (mem_extChartAt_source (f p))).self_of_nhds
  change w.1 ⟨f p, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f p (b4cov_lineEquiv hE 1)⟩ = _
  simpa only [RiemannRochEichler_loc_zero, sub_self, map_zero, zero_add,
    b4cov_transport_zero] using h


/-- Uniform kernel data can be chosen with the prescribed centre outside every exceptional pole set. -/
lemma RiemannRochEichler_local_kernel_data
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (A : Set C) (hA : A.Finite) (p : C) (hp : p ∉ A) :
    ∃ (G : b4c_MeroFun E C) (η : b4c_MeroForm E C hE) (S : Finset C) (N M : ℕ),
      p ∉ S ∧ A ⊆ (S : Set C) ∧ G p = (0 : ℂ) ∧
      deriv (RiemannRochEichler_functionLocal hE G p) 0 ≠ 0 ∧
      HurwitzPrymRR_loc hE η p 0 ≠ 0 ∧
      (∀ r, ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt
        (RiemannRochEichler_functionLocal hE G r) 0) ∧
      (∀ r ∉ S, G r ≠ OnePoint.infty) ∧
      (∀ r, ((-(M : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE η r) 0) ∧
      ∀ r ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE η r) 0 := by
  classical
  obtain ⟨G, hnc, hGp, _, hGd⟩ := RiemannRochEichler_unramified_function hE p
  obtain ⟨P, N, hP, hGo⟩ := RiemannRochEichler_function_pole_bounds hE G hnc
  obtain ⟨η, hηa, hη0⟩ := RiemannRochEichler_local_unit_form hE p
  have hηo : meromorphicOrderAt (HurwitzPrymRR_loc hE η p) 0 = 0 := by
    rw [hηa.meromorphicOrderAt_eq, hηa.analyticOrderAt_eq_zero.mpr hη0]
    rfl
  obtain ⟨M, hMo⟩ := RiemannRochEichler_uniform_form_order hE η ⟨p, by rw [hηo]; exact WithTop.zero_ne_top⟩
  let B := {r : C | ¬ AnalyticAt ℂ (HurwitzPrymRR_loc hE η r) 0}
  have hB : B.Finite := RiemannRochEichler_nonanalytic_finite hE η
  let S := hA.toFinset ∪ P ∪ hB.toFinset
  have hpP : p ∉ P := by
    intro h
    have hi := (hP p).mp h
    rw [hGp] at hi
    exact OnePoint.coe_ne_infty 0 hi
  have hpS : p ∉ S := by
    simp only [S, Finset.mem_union, Set.Finite.mem_toFinset, not_or]
    exact ⟨⟨hp, hpP⟩, fun h ↦ h hηa⟩
  refine ⟨G, η, S, N, M, hpS, ?_, hGp, hGd, hη0, hGo, ?_, hMo, ?_⟩
  · intro r hr
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (hA.mem_toFinset.mpr hr))
  · intro r hr hGr
    apply hr
    exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hP r).mpr hGr))
  · intro r hr
    by_contra h
    apply hr
    exact Finset.mem_union_right _ (hB.mem_toFinset.mpr h)


/-- The centred transition from a chart to itself has derivative one. -/
lemma RiemannRochEichler_self_transition_derivative
    (hE : Module.finrank ℂ E = 1) (p : C) :
    deriv (b4cov_transport hE hE (b4cov_expr E E (id : C → C) p p)
      (extChartAt 𝓘(ℂ, E) p p)) 0 = 1 := by
  let w : TangentBundle 𝓘(ℂ, E) C → ℂ := fun t ↦ (b4cov_lineEquiv hE).symm t.2
  have hw : HurwitzPrymRR_IsLinear w := by
    intro q a u v
    change E at u v
    change (b4cov_lineEquiv hE).symm (a • u + v) =
      a * (b4cov_lineEquiv hE).symm u + (b4cov_lineEquiv hE).symm v
    simp only [map_add, map_smul, smul_eq_mul]
  have hc := RiemannRochEichler_chart_value hE w hw p p (mem_extChartAt_source p)
  dsimp only at hc
  simp only [sub_self, map_zero, RiemannRochEichler_loc_zero] at hc
  change (b4cov_lineEquiv hE).symm (b4cov_lineEquiv hE 1) =
    (b4cov_lineEquiv hE).symm (b4cov_lineEquiv hE 1) * _ at hc
  simpa only [ContinuousLinearEquiv.symm_apply_apply, one_mul] using hc.symm


/-- Analytic germs with distinct derivatives differ throughout a punctured neighbourhood. -/
lemma RiemannRochEichler_analytic_separated
    {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hd : deriv f x ≠ deriv g x) :
    ∀ᶠ z in 𝓝[≠] x, f z ≠ g z := by
  rcases hf.eventually_eq_or_eventually_ne hg with he | he
  · have heq : f =ᶠ[𝓝 x] g := he
    exact (hd heq.deriv_eq).elim
  · exact he


/-- Restricting a jointly analytic modified diagonal kernel to a graph gives the tangent multiplier residue. -/
lemma RiemannRochEichler_joint_graph_residue
    (R : ℂ × ℂ → ℂ) (g η s : ℂ → ℂ)
    (hR : AnalyticAt ℂ R (0, 0)) (hg : AnalyticAt ℂ g 0)
    (hη : AnalyticAt ℂ η 0) (hs : AnalyticAt ℂ s 0)
    (hs0 : s 0 = 0) (hη0 : η 0 ≠ 0) (hg' : deriv g 0 ≠ 0)
    (hs' : deriv s 0 ≠ 1) (hdiag : R (0, 0) = deriv g 0 * η 0) :
    MeromorphicAt (fun z ↦ R (s z, z) * deriv s z / (η z * (g z - g (s z)))) 0 ∧
      residue (fun z ↦ R (s z, z) * deriv s z / (η z * (g z - g (s z)))) 0 =
        deriv s 0 / (1 - deriv s 0) := by
  have hgc : AnalyticAt ℂ (fun z ↦ g (s z)) 0 :=
    AnalyticAt.comp (g := g) (f := s) (by simpa only [hs0] using hg) hs
  have hRc : AnalyticAt ℂ (fun z ↦ R (s z, z)) 0 :=
    AnalyticAt.comp (g := R) (f := fun z ↦ (s z, z))
      (by simpa only [hs0] using hR) (hs.prod analyticAt_id)
  have hnum : AnalyticAt ℂ (fun z ↦ R (s z, z) * deriv s z) 0 := hRc.mul hs.deriv
  have hden : AnalyticAt ℂ (fun z ↦ η z * (g z - g (s z))) 0 := hη.mul (hg.sub hgc)
  have hdergc : HasDerivAt (fun z ↦ g (s z)) (deriv g 0 * deriv s 0) 0 := by
    have hgd : HasDerivAt g (deriv g 0) (s 0) := by
      simpa only [hs0] using hg.differentiableAt.hasDerivAt
    exact hgd.comp 0 hs.differentiableAt.hasDerivAt
  have hd : deriv (fun z ↦ η z * (g z - g (s z))) 0 =
      η 0 * deriv g 0 * (1 - deriv s 0) := by
    change deriv (η * (g - fun z ↦ g (s z))) 0 = _
    rw [(hη.differentiableAt.hasDerivAt.mul
      (hg.differentiableAt.hasDerivAt.sub hdergc)).deriv]
    simp only [Pi.sub_apply]
    rw [hs0, sub_self, mul_zero, zero_add]
    ring
  have hn : 1 - deriv s 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hs')
  have hdne : deriv (fun z ↦ η z * (g z - g (s z))) 0 ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero hη0 hg') hn
  refine ⟨hnum.meromorphicAt.div hden.meromorphicAt, ?_⟩
  rw [residue_div_of_zero_deriv_ne_zero hnum hden (by simp [hs0]) hdne, hd, hs0, hdiag]
  field_simp
  <;> ring


/-- A modified graph product transfers the quotient residue to the original coefficient germ. -/
lemma RiemannRochEichler_graph_residue_of_product
    (A : ℂ → ℂ) (R : ℂ × ℂ → ℂ) (g η s : ℂ → ℂ)
    (hR : AnalyticAt ℂ R (0, 0)) (hg : AnalyticAt ℂ g 0)
    (hη : AnalyticAt ℂ η 0) (hs : AnalyticAt ℂ s 0)
    (hs0 : s 0 = 0) (hη0 : η 0 ≠ 0) (hg' : deriv g 0 ≠ 0)
    (hs' : deriv s 0 ≠ 1) (hdiag : R (0, 0) = deriv g 0 * η 0)
    (he : (fun z ↦ R (s z, z) * deriv s z) =ᶠ[𝓝[≠] 0]
      (fun z ↦ A z * (η z * (g z - g (s z))))) :
    MeromorphicAt A 0 ∧ residue A 0 = deriv s 0 / (1 - deriv s 0) := by
  have hgc : AnalyticAt ℂ (fun z ↦ g (s z)) 0 :=
    AnalyticAt.comp (g := g) (f := s) (by simpa only [hs0] using hg) hs
  have hd : deriv (fun z ↦ g (s z)) 0 = deriv g 0 * deriv s 0 := by
    have hgd : HasDerivAt g (deriv g 0) (s 0) := by
      simpa only [hs0] using hg.differentiableAt.hasDerivAt
    exact (hgd.comp 0 hs.differentiableAt.hasDerivAt).deriv
  have hne : deriv g 0 ≠ deriv (fun z ↦ g (s z)) 0 := by
    rw [hd]
    intro h
    apply hs'
    exact (mul_left_cancel₀ hg' (by simpa only [mul_one] using h.symm))
  have hdiff := RiemannRochEichler_analytic_separated hg hgc hne
  have hunit := hη.continuousAt.eventually_ne hη0
  have hq : A =ᶠ[𝓝[≠] 0]
      (fun z ↦ R (s z, z) * deriv s z / (η z * (g z - g (s z)))) := by
    filter_upwards [he, hdiff, nhdsWithin_le_nhds hunit] with z hz hd hηz
    rw [hz, mul_div_cancel_right₀ _ (mul_ne_zero hηz (sub_ne_zero.mpr hd))]
  obtain ⟨hm, hr⟩ := RiemannRochEichler_joint_graph_residue R g η s hR hg hη hs hs0
    hη0 hg' hs' hdiag
  exact ⟨hm.congr hq.symm, (residue_congr_nhdsNE hq).trans hr⟩


/-- Modified kernel values identify the product of the graph coefficient and its denominator. -/
lemma RiemannRochEichler_graph_modified_product
    (hE : Module.finrank ℂ E = 1)
    (K F : C → TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hK : ∀ p, HurwitzPrymRR_IsLinear (K p))
    (hF : ∀ p, HurwitzPrymRR_IsLinear (F p))
    (η : TangentBundle 𝓘(ℂ, E) C → ℂ) (hη : HurwitzPrymRR_IsLinear η)
    (G : C → ℂ) (U : Set C)
    (hval : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      F y ⟨x, b4cov_lineEquiv hE 1⟩ =
        K x ⟨y, b4cov_lineEquiv hE 1⟩ * (G x - G y) * η ⟨x, b4cov_lineEquiv hE 1⟩)
    (f : C → C) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (p : C) (hfp : f p = p)
    (hpoints : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      let x := (extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
      x ∈ U ∧ f x ∈ U ∧ x ≠ f x) :
    let k := fun z ↦ (extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
    let T := b4cov_transport hE hE (b4cov_expr E E f p p) (extChartAt 𝓘(ℂ, E) p p)
    let d := fun y ↦ deriv (b4cov_transport hE hE (b4cov_expr E E (id : C → C) y p)
      (extChartAt 𝓘(ℂ, E) y y)) 0
    (fun z ↦ HurwitzPrymRR_loc hE ((d (k (T z)))⁻¹ • F (k (T z))) p z * deriv T z)
      =ᶠ[𝓝[≠] 0]
    (fun z ↦ HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p z *
      (HurwitzPrymRR_loc hE η p z * (G (k z) - G (k (T z))))) := by
  let φ := extChartAt 𝓘(ℂ, E) p
  let k := fun z ↦ φ.symm (φ p + b4cov_lineEquiv hE z)
  let T := b4cov_transport hE hE (b4cov_expr E E f p p) (φ p)
  have hps : p ∈ φ.source := mem_extChartAt_source p
  have hkp : k 0 = p := by simp [k, φ]
  have hlin : ContinuousAt (fun z : ℂ ↦ φ p + b4cov_lineEquiv hE z) 0 :=
    continuous_const.continuousAt.add (b4cov_lineEquiv hE).continuous.continuousAt
  have hk : ContinuousAt k 0 := by
    apply ((continuousOn_extChartAt_symm p).continuousAt _).comp hlin
    apply (isOpen_extChartAt_target p).mem_nhds
    simpa only [map_zero, add_zero] using mem_extChartAt_target p
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ),
      φ p + b4cov_lineEquiv hE z ∈ φ.target ∧ f (k z) ∈ φ.source := by
    have h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), φ p + b4cov_lineEquiv hE z ∈ φ.target :=
      hlin.preimage_mem_nhds
        (by simpa only [map_zero, add_zero] using (isOpen_extChartAt_target p).mem_nhds (φ.map_source hps))
    have h₂ : ∀ᶠ z in 𝓝 (0 : ℂ), f (k z) ∈ φ.source :=
      (hf.continuous.continuousAt.comp hk).preimage_mem_nhds
        (by change φ.source ∈ 𝓝 (f (k 0)); rw [hkp, hfp]; exact (isOpen_extChartAt_source p).mem_nhds hps)
    exact h₁.and h₂
  have hloc := RiemannRochEichler_graph_loc hE K hK f hf p p (by rw [hfp]; exact hps)
  simp only [hfp, sub_self, map_zero, zero_add] at hloc
  filter_upwards [hpoints, nhdsWithin_le_nhds hnear, nhdsWithin_le_nhds hloc] with z hz hn hl
  have hcx : (b4cov_lineEquiv hE).symm (φ (k z) - φ p) = z := by
    rw [φ.right_inv hn.1, add_sub_cancel_left]
    exact (b4cov_lineEquiv hE).symm_apply_apply z
  have hT : T z = (b4cov_lineEquiv hE).symm (φ (f (k z)) - φ p) := by
    change (b4cov_lineEquiv hE).symm (φ (f (k z))) -
      (b4cov_lineEquiv hE).symm (φ (f (φ.symm (φ p)))) = _
    rw [φ.left_inv hps, hfp, map_sub]
  have hkT : k (T z) = f (k z) := by
    rw [hT]
    dsimp only [k]
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, φ.left_inv hn.2]
  have hv := RiemannRochEichler_fixed_chart_modified_value hE (F (f (k z))) (K (k z)) η
    (hF _) (hK _) hη p p (k z) (f (k z)) (φ.map_target hn.1) hn.2
    (G (k z) - G (f (k z))) (hval _ hz.1 _ hz.2.1 hz.2.2)
  dsimp only at hv
  rw [hcx, ← hT] at hv
  change HurwitzPrymRR_loc hE
    ((deriv (b4cov_transport hE hE (b4cov_expr E E (id : C → C) (k (T z)) p)
      (extChartAt 𝓘(ℂ, E) (k (T z)) (k (T z)))) 0)⁻¹ • F (k (T z))) p z * deriv T z =
    HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p z *
      (HurwitzPrymRR_loc hE η p z * (G (k z) - G (k (T z))))
  rw [hkT, hv, hl]
  dsimp only [k, T, φ]
  ring


/-- A fixed point with multiplier different from one is isolated within any prescribed neighbourhood. -/
lemma RiemannRochEichler_graph_points_near_fixed
    (hE : Module.finrank ℂ E = 1) (f : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (p : C) (hfp : f p = p)
    (U : Set C) (hU : U ∈ 𝓝 p)
    (hd : deriv (b4cov_transport hE hE (b4cov_expr E E f p p)
      (extChartAt 𝓘(ℂ, E) p p)) 0 ≠ 1) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      let x := (extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
      x ∈ U ∧ f x ∈ U ∧ x ≠ f x := by
  let φ := extChartAt 𝓘(ℂ, E) p
  let k := fun z ↦ φ.symm (φ p + b4cov_lineEquiv hE z)
  let T := b4cov_transport hE hE (b4cov_expr E E f p p) (φ p)
  have hps : p ∈ φ.source := mem_extChartAt_source p
  have hkp : k 0 = p := by simp [k, φ]
  have hlin : ContinuousAt (fun z : ℂ ↦ φ p + b4cov_lineEquiv hE z) 0 :=
    continuous_const.continuousAt.add (b4cov_lineEquiv hE).continuous.continuousAt
  have hk : ContinuousAt k 0 := by
    apply ((continuousOn_extChartAt_symm p).continuousAt _).comp hlin
    apply (isOpen_extChartAt_target p).mem_nhds
    simpa only [map_zero, add_zero] using mem_extChartAt_target p
  have h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), k z ∈ U :=
    hk.preimage_mem_nhds (by rw [hkp]; exact hU)
  have h₂ : ∀ᶠ z in 𝓝 (0 : ℂ), f (k z) ∈ U :=
    (hf.continuous.continuousAt.comp hk).preimage_mem_nhds
      (by change U ∈ 𝓝 (f (k 0)); rw [hkp, hfp]; exact hU)
  have ht : ∀ᶠ z in 𝓝 (0 : ℂ), φ p + b4cov_lineEquiv hE z ∈ φ.target :=
    hlin.preimage_mem_nhds (by simpa only [map_zero, add_zero] using
      (isOpen_extChartAt_target p).mem_nhds (φ.map_source hps))
  have hTa : AnalyticAt ℂ T 0 := by
    apply b4cov_transport_analyticAt
    apply b4cov_analyticAt_chart f hf p p _ (φ.map_source hps)
    change f (φ.symm (φ p)) ∈ φ.source
    rw [φ.left_inv hps, hfp]
    exact hps
  have hsep : ∀ᶠ z in 𝓝[≠] (0 : ℂ), T z ≠ z :=
    RiemannRochEichler_analytic_separated hTa analyticAt_id (by simpa only [deriv_id''] using hd)
  filter_upwards [nhdsWithin_le_nhds h₁, nhdsWithin_le_nhds h₂,
    nhdsWithin_le_nhds ht, hsep] with z hz₁ hz₂ hzt hzs
  refine ⟨hz₁, hz₂, ?_⟩
  intro he
  apply hzs
  change (b4cov_lineEquiv hE).symm (φ (f (k z))) -
    (b4cov_lineEquiv hE).symm (φ (f (φ.symm (φ p)))) = z
  rw [← he, φ.left_inv hps, hfp, ← map_sub, φ.right_inv hzt, add_sub_cancel_left]
  exact (b4cov_lineEquiv hE).symm_apply_apply z


/-- An analytic modified kernel determines the residue of the actual graph differential at a fixed point. -/
lemma RiemannRochEichler_graph_fixed_residue
    (hE : Module.finrank ℂ E = 1)
    (K F : C → TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hK : ∀ p, HurwitzPrymRR_IsLinear (K p))
    (hF : ∀ p, HurwitzPrymRR_IsLinear (F p))
    (η : TangentBundle 𝓘(ℂ, E) C → ℂ) (hηlin : HurwitzPrymRR_IsLinear η)
    (G : C → ℂ) (U : Set C)
    (hval : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      F y ⟨x, b4cov_lineEquiv hE 1⟩ =
        K x ⟨y, b4cov_lineEquiv hE 1⟩ * (G x - G y) * η ⟨x, b4cov_lineEquiv hE 1⟩)
    (f : C → C) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (p : C) (hfp : f p = p)
    (hU : U ∈ 𝓝 p)
    (hη : AnalyticAt ℂ (HurwitzPrymRR_loc hE η p) 0)
    (hη0 : HurwitzPrymRR_loc hE η p 0 ≠ 0)
    (hg : AnalyticAt ℂ (fun z ↦ G ((extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) 0)
    (hg' : deriv (fun z ↦ G ((extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) 0 ≠ 0)
    (hd : deriv (b4cov_transport hE hE (b4cov_expr E E f p p)
      (extChartAt 𝓘(ℂ, E) p p)) 0 ≠ 1)
    (hdiag : HurwitzPrymRR_loc hE (F p) p 0 =
      deriv (fun z ↦ G ((extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) 0 * HurwitzPrymRR_loc hE η p 0)
    (hR :
      let k := fun z ↦ (extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
      let d := fun y ↦ deriv (b4cov_transport hE hE (b4cov_expr E E (id : C → C) y p)
        (extChartAt 𝓘(ℂ, E) y y)) 0
      AnalyticAt ℂ (fun z : ℂ × ℂ ↦ HurwitzPrymRR_loc hE ((d (k z.1))⁻¹ • F (k z.1)) p z.2)
        (0, 0)) :
    let A := HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p
    let μ := deriv (b4cov_transport hE hE (b4cov_expr E E f p p)
      (extChartAt 𝓘(ℂ, E) p p)) 0
    MeromorphicAt A 0 ∧ residue A 0 = μ / (1 - μ) := by
  let k := fun z ↦ (extChartAt 𝓘(ℂ, E) p).symm
    (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
  let T := b4cov_transport hE hE (b4cov_expr E E f p p) (extChartAt 𝓘(ℂ, E) p p)
  let d := fun y ↦ deriv (b4cov_transport hE hE (b4cov_expr E E (id : C → C) y p)
    (extChartAt 𝓘(ℂ, E) y y)) 0
  let R := fun z : ℂ × ℂ ↦ HurwitzPrymRR_loc hE ((d (k z.1))⁻¹ • F (k z.1)) p z.2
  have hps := mem_extChartAt_source (I := 𝓘(ℂ, E)) p
  have hTa : AnalyticAt ℂ T 0 := by
    apply b4cov_transport_analyticAt
    apply b4cov_analyticAt_chart f hf p p _ (mem_extChartAt_target p)
    simpa only [(extChartAt 𝓘(ℂ, E) p).left_inv hps, hfp] using hps
  have hT0 : T 0 = 0 := b4cov_transport_zero _ _ _ _
  have hkp : k 0 = p := by simp [k]
  have hRp : R (0, 0) = HurwitzPrymRR_loc hE (F p) p 0 := by
    dsimp only [R]
    rw [hkp]
    have hd₀ : d p = 1 := RiemannRochEichler_self_transition_derivative hE p
    rw [hd₀, inv_one, one_smul]
  apply RiemannRochEichler_graph_residue_of_product _ R (fun z ↦ G (k z))
    (HurwitzPrymRR_loc hE η p) T hR hg hη hTa hT0 hη0 hg' hd
    (hRp.trans hdiag)
  exact RiemannRochEichler_graph_modified_product hE K F hK hF η hηlin G U hval f hf p hfp
    (RiemannRochEichler_graph_points_near_fixed hE f hf p hfp U hU hd)


/-- The diagonal value of a modified kernel representative is the derivative factor times the differential coefficient. -/
lemma RiemannRochEichler_modified_representative_diagonal_value
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (ha : Function.Injective a) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (q y : C) (hq : q ∉ Set.range a) (hy : y ∉ Set.range a) (hyq : y ≠ q)
    (K : C → b4c_MeroForm E C hE)
    (hK : ∀ p, p ∉ Set.range a → p ≠ q →
      b4c_res (hE := hE) (K p) p = -1 ∧ b4c_res (hE := hE) (K p) q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE (K p) (a i)) 0) ∧
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0)
    (G : b4c_MeroFun E C) (hGy : G y ≠ OnePoint.infty)
    (η : b4c_MeroForm E C hE) (hη : AnalyticAt ℂ (HurwitzPrymRR_loc hE η y) 0)
    (v : TangentBundle 𝓘(ℂ, E) C → ℂ) (hv : AnalyticAt ℂ (HurwitzPrymRR_loc hE v y) 0)
    (he : HurwitzPrymRR_loc hE v y =ᶠ[𝓝[≠] 0] (fun t ↦
      (residue (fun z ↦ HurwitzPrymRR_loc hE
        (K ((extChartAt 𝓘(ℂ, E) y).symm
          (extChartAt 𝓘(ℂ, E) y y + b4cov_lineEquiv hE t))) y z / z) 0) *
        (RiemannRochEichler_functionLocal hE G y t - (G y).elim 0 id) *
          HurwitzPrymRR_loc hE η y t)) :
    HurwitzPrymRR_loc hE v y 0 =
      deriv (RiemannRochEichler_functionLocal hE G y) 0 * HurwitzPrymRR_loc hE η y 0 := by
  obtain ⟨hm, ho, _, hr⟩ := RiemannRochEichler_parameter_pole_data hE a ha b hb q y hq hy hyq K hK
  have hG : AnalyticAt ℂ (fun t ↦ RiemannRochEichler_functionLocal hE G y t - (G y).elim 0 id) 0 :=
    (RiemannRochEichler_functionLocal_analytic hE G y hGy).sub analyticAt_const
  have hG0 : RiemannRochEichler_functionLocal hE G y 0 - (G y).elim 0 id = 0 := by
    simp [RiemannRochEichler_functionLocal]
  obtain ⟨f, hf, hef, hf0⟩ := RiemannRochEichler_cancel_simple_pole (hm y) (ho y) hG hG0
  have he' : HurwitzPrymRR_loc hE v y =ᶠ[𝓝[≠] 0] f * HurwitzPrymRR_loc hE η y :=
    he.trans (hef.mul Filter.EventuallyEq.rfl)
  have hval := (hv.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hf.mul hη).continuousAt).mp he' |>.self_of_nhds
  rw [hr, one_mul] at hf0
  change f 0 = deriv (fun t ↦ RiemannRochEichler_functionLocal hE G y t - (G y).elim 0 id) 0 at hf0
  rw [deriv_sub_const] at hf0
  simpa only [Pi.mul_apply, hf0] using hval


/-- The normalized third-kind family has the fixed-point graph residue. -/
lemma RiemannRochEichler_normalized_graph_fixed_residue
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (ha : Function.Injective a) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (q : C) (hq : q ∉ Set.range a)
    (K : C → b4c_MeroForm E C hE)
    (hK : ∀ p, p ∉ Set.range a → p ≠ q →
      b4c_res (hE := hE) (K p) p = -1 ∧ b4c_res (hE := hE) (K p) q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → AnalyticAt ℂ (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0)
    (f : C → C) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (p : C) (hfp : f p = p)
    (hp : p ∉ Set.range a) (hpq : p ≠ q)
    (hd : deriv (b4cov_transport hE hE (b4cov_expr E E f p p)
      (extChartAt 𝓘(ℂ, E) p p)) 0 ≠ 1) :
    let A := HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p
    let μ := deriv (b4cov_transport hE hE (b4cov_expr E E f p p)
      (extChartAt 𝓘(ℂ, E) p p)) 0
    MeromorphicAt A 0 ∧ residue A 0 = μ / (1 - μ) := by
  classical
  have hnorm : ∀ p, p ∉ Set.range a → p ≠ q →
      b4c_res (hE := hE) (K p) p = -1 ∧ b4c_res (hE := hE) (K p) q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE (K p) (a i)) 0) ∧
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0 := by
    intro p hp hpq
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hK p hp hpq
    exact ⟨h₁, h₂, h₃, fun x hxp hxq ↦ (h₄ x hxp hxq).meromorphicOrderAt_nonneg,
      fun i ↦ h₄ (a i) (fun h ↦ hp ⟨i, h⟩) (fun h ↦ hq ⟨i, h⟩), h₅⟩
  obtain ⟨G, η, S, N, M, hpS, hAS, _, hGd, hη0, hGo, hGout, hηo, hηout⟩ :=
    RiemannRochEichler_local_kernel_data hE (Set.range a ∪ {q})
      ((Set.finite_range a).union (Set.finite_singleton q)) p (fun h ↦ h.elim hp hpq)
  have hSa : ∀ i, a i ∈ S := fun i ↦ hAS (Or.inl ⟨i, rfl⟩)
  have hSq : q ∈ S := hAS (Or.inr rfl)
  have hFA (y : C) (hy : y ∉ S) : y ∉ Set.range a := by
    rintro ⟨i, rfl⟩
    exact hy (hSa i)
  have hFq (y : C) (hy : y ∉ S) : y ≠ q := fun he ↦ hy (he ▸ hSq)
  obtain ⟨W, hfin, F, hW, hrep, hjoint⟩ :=
    RiemannRochEichler_joint_modified_kernel_family hE a ha b hb q hq K hK
      S hSa hSq G N M hGo hGout η hηo hηout
  apply RiemannRochEichler_graph_fixed_residue hE (fun x ↦ (K x).1) (fun y ↦ (F y).1)
    (fun x ↦ (K x).property.1) (fun y ↦ (hW _ (F y).property).1.1)
    η η.property.1 (fun x ↦ (G x).elim 0 id) ((S : Set C)ᶜ) _ f hf p hfp
    (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hpS) (hηout p hpS) hη0
    (RiemannRochEichler_functionLocal_analytic hE G p (hGout p hpS)) hGd hd
  · exact RiemannRochEichler_modified_representative_diagonal_value hE a ha b hb q p hq
      hp hpq K hnorm G (hGout p hpS) η (hηout p hpS) (F p).1
      ((hW _ (F p).property).2.1 p hpS) (hrep p hpS p)
  · exact hjoint p hpS p hpS
  · intro x hx y hy hxy
    have hv := RiemannRochEichler_modified_representative_value hE a ha b hb q y hq
      (hFA y hy) (hFq y hy) K hnorm x (hFA x hx) (hFq x hx) hxy G (hGout x hx)
      η (hηout x hx) (F y).1 ((hW _ (F y).property).2.1 x hx) (hrep y hy x)
    rw [RiemannRochEichler_residue_germ_value
      ((hK x (hFA x hx) (hFq x hx)).2.2.2.1 y (Ne.symm hxy) (hFq y hy))
      Filter.EventuallyEq.rfl, RiemannRochEichler_loc_zero] at hv
    exact hv


/-- The normalized graph differential has the tangent-rotation residue at fixed points. -/
lemma RiemannRochEichler_normalized_graph_rotation_residue
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (ha : Function.Injective a) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (q : C) (hq : q ∉ Set.range a)
    (K : C → b4c_MeroForm E C hE)
    (hK : ∀ p, p ∉ Set.range a → p ≠ q →
      b4c_res (hE := hE) (K p) p = -1 ∧ b4c_res (hE := hE) (K p) q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → AnalyticAt ℂ (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0)
    (s : C ≃ₜ C) (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s)
    (hne : s ≠ Homeomorph.refl C) (n : ℕ) (hn : 0 < n) (hord : s^[n] = id)
    (p : C) (hsp : s p = p) (hp : p ∉ Set.range a) (hpq : p ≠ q) :
    let A := HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨s t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) s t.1 t.2⟩) p
    MeromorphicAt A 0 ∧ residue A 0 = b4c_rotation hE s p / (1 - b4c_rotation hE s p) := by
  have hsrc : s ((extChartAt 𝓘(ℂ, E) p).symm (extChartAt 𝓘(ℂ, E) p p)) ∈
      (extChartAt 𝓘(ℂ, E) p).source := by
    rw [extChartAt_to_inv, hsp]
    exact mem_extChartAt_source p
  have hA := b4cov_analyticAt_chart s hs p p _
    (mem_extChartAt_target p) hsrc
  have hD : deriv (b4cov_transport hE hE (b4cov_expr E E s p p)
      (extChartAt 𝓘(ℂ, E) p p)) 0 = b4c_rotation hE s p := by
    rw [b4cov_transport_deriv hE hE 0 (by simpa only [map_zero, add_zero, b4cov_expr]
      using hA.differentiableAt)]
    simp only [map_zero, add_zero]
    simpa only [b4cov_expr, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id] using (b4c_rotation_chart_independent_aux hE s hs p hsp
      (chartAt E p) (chart_mem_atlas E p) (mem_chart_source E p)).symm
  have hDne : deriv (b4cov_transport hE hE (b4cov_expr E E s p p)
      (extChartAt 𝓘(ℂ, E) p p)) 0 ≠ 1 := by
    rw [hD]
    exact RiemannRochTop_rotation_ne_one hE s hs hne n hn hord p hsp
  simpa only [hD] using RiemannRochEichler_normalized_graph_fixed_residue hE a ha b hb q hq
    K hK s hs p hsp hp hpq hDne


/-- A lower bound on parameter coordinates passes to a graph with regular evaluation germs. -/
lemma RiemannRochEichler_graph_order_bound_in_parameter
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ev : X → Module.Dual ℂ V) (hsep : ∀ v, (∀ z, ev z v = 0) → v = 0)
    (J : V →ₗ[ℂ] (ℂ → ℂ)) (F : ℂ → V) (x : ℂ) (k : WithTop ℤ)
    (hF : ∀ z, MeromorphicAt (fun t ↦ ev z (F t)) x)
    (ho : ∀ z, k ≤ meromorphicOrderAt (fun t ↦ ev z (F t)) x)
    (hJ : ∀ v, MeromorphicAt (J v) x)
    (hJo : ∀ v, 0 ≤ meromorphicOrderAt (J v) x) :
    k ≤ meromorphicOrderAt (fun z ↦ J (F z) z) x := by
  classical
  let P : Module.Dual ℂ V →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun l z ↦ l (F z)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hs : Submodule.span ℂ (Set.range ev) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    by_contra h
    push Not at h
    exact hv (hsep v (fun z ↦ h (ev z) ⟨z, rfl⟩))
  have hb : ∀ l : Module.Dual ℂ V, MeromorphicAt (P l) x ∧
      k ≤ meromorphicOrderAt (P l) x := by
    intro l
    apply RiemannRochEichler_order_bound_span P (Set.range ev) x k _ l
    · rw [hs]
      exact Submodule.mem_top
    · rintro _ ⟨z, rfl⟩
      exact ⟨hF z, ho z⟩
  let b := Module.finBasis ℂ V
  let Q := fun i z ↦ b.coord i (F z) * J (b i) z
  have hQ i : MeromorphicAt (Q i) x ∧ k ≤ meromorphicOrderAt (Q i) x := by
    refine ⟨(hb (b.coord i)).1.mul (hJ (b i)), ?_⟩
    change k ≤ meromorphicOrderAt (P (b.coord i) * J (b i)) x
    rw [meromorphicOrderAt_mul (hb (b.coord i)).1 (hJ (b i))]
    simpa only [add_zero] using add_le_add (hb (b.coord i)).2 (hJo (b i))
  have he : (fun z ↦ J (F z) z) = ∑ i, Q i := by
    funext z
    have h := congrArg (fun v : V ↦ J v z) (b.sum_repr (F z))
    simpa only [Q, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply] using h.symm
  rw [he]
  have hsum : ∑ i, Q i ∈ Submodule.span ℂ (Set.range Q) :=
    Submodule.sum_mem _ (fun i hi ↦ Submodule.subset_span ⟨i, rfl⟩)
  exact (RiemannRochEichler_order_bound_span (LinearMap.id : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ))
    (Set.range Q) x k (by rintro _ ⟨i, rfl⟩; exact hQ i) _ hsum).2


/-- When the parameter coordinates have simple poles, graph residues are obtained by freezing the analytic variable. -/
lemma RiemannRochEichler_graph_residue_in_parameter
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ev : X → Module.Dual ℂ V) (hsep : ∀ v, (∀ z, ev z v = 0) → v = 0)
    (J : V →ₗ[ℂ] (ℂ → ℂ)) (F : ℂ → V) (x : ℂ)
    (hF : ∀ z, MeromorphicAt (fun t ↦ ev z (F t)) x)
    (ho : ∀ z, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun t ↦ ev z (F t)) x)
    (hJ : ∀ v, AnalyticAt ℂ (J v) x) :
    MeromorphicAt (fun z ↦ J (F z) z) x ∧
      residue (fun z ↦ J (F z) z) x = residue (fun z ↦ J (F z) x) x := by
  classical
  let P : Module.Dual ℂ V →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun l z ↦ l (F z)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hs : Submodule.span ℂ (Set.range ev) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    by_contra h
    push Not at h
    exact hv (hsep v (fun z ↦ h (ev z) ⟨z, rfl⟩))
  have hb : ∀ l : Module.Dual ℂ V, MeromorphicAt (P l) x ∧
      (-1 : WithTop ℤ) ≤ meromorphicOrderAt (P l) x := by
    intro l
    apply RiemannRochEichler_order_bound_span P (Set.range ev) x (-1) _ l
    · rw [hs]
      exact Submodule.mem_top
    · rintro _ ⟨z, rfl⟩
      exact ⟨hF z, ho z⟩
  let b := Module.finBasis ℂ V
  let Q := fun i z ↦ b.coord i (F z) * J (b i) z
  let Q₀ := fun i z ↦ b.coord i (F z) * J (b i) x
  have hQ i : MeromorphicAt (Q i) x := (hb (b.coord i)).1.mul (hJ (b i)).meromorphicAt
  have hQ₀ i : MeromorphicAt (Q₀ i) x := (hb (b.coord i)).1.mul (MeromorphicAt.const _ _)
  have he (z y : ℂ) : J (F z) y = ∑ i, b.coord i (F z) * J (b i) y := by
    have h := congrArg (fun v : V ↦ J v y) (b.sum_repr (F z))
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply] using h.symm
  have hr i : residue (Q i) x = residue (Q₀ i) x := by
    have h₁ := RiemannRochEichler_residue_mul_analytic (hb (b.coord i)).1
      (hb (b.coord i)).2 (hJ (b i))
    have h₂ := RiemannRochEichler_residue_mul_analytic (hb (b.coord i)).1
      (hb (b.coord i)).2 (analyticAt_const (v := J (b i) x))
    exact h₁.trans h₂.symm
  refine ⟨RiemannRochEichler_finite_family_graph_meromorphic ev hsep J F x hF
    (fun v ↦ (hJ v).meromorphicAt), ?_⟩
  have h₁ : (fun z ↦ J (F z) z) = ∑ i, Q i := by
    funext z
    simpa only [Finset.sum_apply, Q] using he z z
  have h₂ : (fun z ↦ J (F z) x) = ∑ i, Q₀ i := by
    funext z
    simpa only [Finset.sum_apply, Q₀] using he z x
  rw [h₁, h₂, residue_sum Finset.univ (fun i hi ↦ hQ i),
    residue_sum Finset.univ (fun i hi ↦ hQ₀ i)]
  exact Finset.sum_congr rfl (fun i hi ↦ hr i)


/-- Simple evaluation poles determine modified graph residues by freezing the regular parameter variable. -/
lemma RiemannRochEichler_modified_graph_evaluation_residue [T1Space C]
    (hE : Module.finrank ℂ E = 1) (S : Set C) (hS : S.Finite)
    (W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ)) [Module.Finite ℂ W]
    (hw : ∀ w : W, HurwitzPrymRR_IsLinear w.1)
    (ha : ∀ w : W, ∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE w.1 p) 0)
    (hz : ∀ w : W, ∀ p ∈ S, ∀ u, w.1 ⟨p, u⟩ = 0)
    (K : C → b4c_MeroForm E C hE) (G : b4c_MeroFun E C) (β : C → ℂ)
    (F : C → W)
    (hF : ∀ y ∉ S, ∀ r ∉ S, r ≠ y →
      (F y).1 ⟨r, b4cov_lineEquiv hE 1⟩ = HurwitzPrymRR_loc hE (K r) y 0 *
        ((G r).elim 0 id - (G y).elim 0 id) * β r)
    (e p : C) (hp : p ∉ S) (hG : G e ≠ OnePoint.infty)
    (hK : ∀ r ∉ S, r ≠ e → (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K r) e) 0)
    (T : ℂ → ℂ) (hT : AnalyticAt ℂ T 0) (hT0 : T 0 = 0) (hTd : deriv T 0 ≠ 0) :
    let j := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
      (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
    let d := fun t ↦ deriv (b4cov_transport hE hE
      (b4cov_expr E E (id : C → C) (j t) e) (extChartAt 𝓘(ℂ, E) (j t) (j t))) 0
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt
      (fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p z) 0 ∧
    residue (fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p z) 0 =
      residue (fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p 0) 0 := by
  let j := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
    (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
  let d := fun t ↦ deriv (b4cov_transport hE hE
    (b4cov_expr E E (id : C → C) (j t) e) (extChartAt 𝓘(ℂ, E) (j t) (j t))) 0
  let A : ℂ → W := fun z ↦ (d (T z))⁻¹ • F (j (T z))
  let ev : {r : C // r ∉ S ∪ {e}} → Module.Dual ℂ W :=
    fun r ↦ (LinearMap.proj ⟨r.1, b4cov_lineEquiv hE 1⟩).comp W.subtype
  have hsep : ∀ w : W, (∀ r, ev r w = 0) → w = 0 := by
    intro w he
    apply Subtype.ext
    apply RiemannRochEichler_evaluations_separate_off_finite hE w.1 (hw w) S {e} hS
      (Set.finite_singleton e) (ha w) (hz w)
    intro r hr
    exact he ⟨r, hr⟩
  let J : W →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun w ↦ HurwitzPrymRR_loc hE w.1 p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcoords (r : {r : C // r ∉ S ∪ {e}}) :
      MeromorphicAt (fun z ↦ ev r (A z)) 0 ∧
      (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ ev r (A z)) 0 := by
    have hrS : r.1 ∉ S := fun h ↦ r.2 (Or.inl h)
    have hre : r.1 ≠ e := fun h ↦ r.2 (Or.inr h)
    let B := fun t ↦ (d t)⁻¹ * (F (j t)).1 ⟨r.1, b4cov_lineEquiv hE 1⟩
    have hm : MeromorphicAt B 0 := RiemannRochEichler_chart_scaled_evaluation_meromorphic
      hE S hS K G β (fun y ↦ (F y).1) hF e r.1 hrS
    have he := RiemannRochEichler_chart_scaled_evaluation_germ
      hE S hS K G β (fun y ↦ (F y).1) hF e r.1 hrS
    let U := fun t ↦ ((G r.1).elim 0 id - RiemannRochEichler_functionLocal hE G e t) * β r.1
    have hU : AnalyticAt ℂ U 0 :=
      (analyticAt_const.sub (RiemannRochEichler_functionLocal_analytic hE G e hG)).mul analyticAt_const
    have he' : B =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE (K r.1) e * U := by
      filter_upwards [he] with t ht
      exact ht.trans (mul_assoc _ _ _)
    have ho : (-1 : WithTop ℤ) ≤ meromorphicOrderAt B 0 := by
      rw [meromorphicOrderAt_congr he', meromorphicOrderAt_mul ((K r.1).property.2 e) hU.meromorphicAt]
      simpa only [add_zero] using add_le_add (hK r.1 hrS hre) hU.meromorphicOrderAt_nonneg
    have hmT : MeromorphicAt B (T 0) := hT0.symm ▸ hm
    refine ⟨hmT.comp_analyticAt hT, ?_⟩
    change (-1 : WithTop ℤ) ≤ meromorphicOrderAt (B ∘ T) 0
    rw [meromorphicOrderAt_comp_of_deriv_ne_zero hT hTd, hT0]
    exact ho
  exact ⟨RiemannRochEichler_graph_order_bound_in_parameter ev hsep J A 0 (-1)
    (fun r ↦ (hcoords r).1) (fun r ↦ (hcoords r).2)
    (fun w ↦ (ha w p hp).meromorphicAt) (fun w ↦ (ha w p hp).meromorphicOrderAt_nonneg),
    (RiemannRochEichler_graph_residue_in_parameter ev hsep J A 0
      (fun r ↦ (hcoords r).1) (fun r ↦ (hcoords r).2) (fun w ↦ ha w p hp)).2⟩


/-- Pullback by a regular analytic coordinate preserves the residue of a simple meromorphic pole. -/
lemma RiemannRochEichler_simple_pole_pullback
    {f T : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (ho : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f 0)
    (hT : AnalyticAt ℂ T 0) (hT0 : T 0 = 0) (hd : deriv T 0 ≠ 0) :
    residue (fun z ↦ f (T z) * deriv T z) 0 = residue f 0 := by
  obtain ⟨g, hg, he, hg0⟩ := RiemannRochEichler_cancel_simple_pole hf ho analyticAt_id rfl
  have hnc : ¬ EventuallyConst T (𝓝 0) := by
    intro hc
    obtain ⟨c, hc⟩ := hc.eventuallyEq_const
    exact hd (hc.deriv_eq.trans (deriv_const _ _))
  have ht : Tendsto T (𝓝[≠] 0) (𝓝[≠] 0) := by
    have h := hT.map_nhdsNE hnc
    rw [hT0] at h
    exact h
  have heT := he.comp_tendsto ht
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), T z ≠ 0 := ht self_mem_nhdsWithin
  have hquot : (fun z ↦ f (T z) * deriv T z) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z ↦ (g (T z) * deriv T z) / T z) := by
    filter_upwards [heT, hne] with z hz hnez
    change f (T z) * T z = g (T z) at hz
    rw [← hz]
    field_simp
  have hgT : AnalyticAt ℂ (fun z ↦ g (T z) * deriv T z) 0 :=
    ((hT0.symm ▸ hg).comp hT).mul hT.deriv
  rw [residue_congr_nhdsNE hquot,
    residue_div_of_zero_deriv_ne_zero hgT hT hT0 hd, hT0, hg0]
  simp only [deriv_id, mul_one, mul_div_cancel_right₀ _ hd]


/-- An evaluation pole contributes its differential residue to an off-diagonal graph. -/
lemma RiemannRochEichler_graph_evaluation_residue
    [T1Space C] (hE : Module.finrank ℂ E = 1) (S : Set C) (hS : S.Finite)
    (W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ)) [Module.Finite ℂ W]
    (hw : ∀ w : W, b4c_IsMeroForm hE w.1)
    (ha : ∀ w : W, ∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE w.1 p) 0)
    (hz : ∀ w : W, ∀ p ∈ S, ∀ u, w.1 ⟨p, u⟩ = 0)
    (K : C → b4c_MeroForm E C hE) (G : b4c_MeroFun E C)
    (η : b4c_MeroForm E C hE) (F : C → W)
    (hF : ∀ y ∉ S, ∀ r ∉ S, r ≠ y →
      (F y).1 ⟨r, b4cov_lineEquiv hE 1⟩ = HurwitzPrymRR_loc hE (K r) y 0 *
        ((G r).elim 0 id - (G y).elim 0 id) * η ⟨r, b4cov_lineEquiv hE 1⟩)
    (f : C → C) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (hfi : Function.Injective f)
    (p : C) (hp : p ∉ S)
    (hηa : AnalyticAt ℂ (HurwitzPrymRR_loc hE η p) 0)
    (hη0 : HurwitzPrymRR_loc hE η p 0 ≠ 0)
    (hGp : G p ≠ OnePoint.infty) (hGe : G (f p) ≠ OnePoint.infty)
    (hsep : (G p).elim 0 id ≠ (G (f p)).elim 0 id)
    (hK : ∀ r ∉ S, r ≠ f p → (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K r) (f p)) 0) :
    residue (HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p) 0 =
      residue (HurwitzPrymRR_loc hE (K p) (f p)) 0 := by
  let k := fun z ↦ (extChartAt 𝓘(ℂ, E) p).symm
    (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
  let j := fun z ↦ (extChartAt 𝓘(ℂ, E) (f p)).symm
    (extChartAt 𝓘(ℂ, E) (f p) (f p) + b4cov_lineEquiv hE z)
  let T := b4cov_transport hE hE (b4cov_expr E E f p (f p)) (extChartAt 𝓘(ℂ, E) p p)
  let d := fun t ↦ deriv (b4cov_transport hE hE
    (b4cov_expr E E (id : C → C) (j t) (f p)) (extChartAt 𝓘(ℂ, E) (j t) (j t))) 0
  let N := fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p z * deriv T z
  let D := fun z ↦ HurwitzPrymRR_loc hE η p z *
    ((G (k z)).elim 0 id - (G (f (k z))).elim 0 id)
  have hTa : AnalyticAt ℂ T 0 := by
    apply b4cov_transport_analyticAt
    apply b4cov_analyticAt_chart f hf p (f p) _ (mem_extChartAt_target p)
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source (f p)
  have hT0 : T 0 = 0 := b4cov_transport_zero _ _ _ _
  have hN : MeromorphicAt N 0 :=
    (RiemannRochEichler_modified_graph_meromorphic hE S hS W hw ha hz K G
      (fun r ↦ η ⟨r, b4cov_lineEquiv hE 1⟩) F hF (f p) p T hTa hT0).mul hTa.deriv.meromorphicAt
  have hTd : deriv T 0 ≠ 0 := RiemannRochEichler_graph_coordinate_derivative hE f hf hfi p
  have hnc : ¬ EventuallyConst T (𝓝 0) := by
    intro hc
    obtain ⟨c, hc⟩ := hc.eventuallyEq_const
    exact hTd (hc.deriv_eq.trans (deriv_const _ _))
  have ht : Tendsto T (𝓝[≠] 0) (𝓝[≠] 0) := by
    have h := hTa.map_nhdsNE hnc
    rw [hT0] at h
    exact h
  have hB := RiemannRochEichler_modified_graph_evaluation_residue hE S hS W
    (fun w ↦ (hw w).1) ha hz K G (fun r ↦ η ⟨r, b4cov_lineEquiv hE 1⟩)
    F hF (f p) p hp hGe hK T hTa hT0 hTd
  have hpe : p ≠ f p := fun h ↦ hsep (congrArg (fun x ↦ (G x).elim 0 id) h)
  let R := fun t ↦ HurwitzPrymRR_loc hE (K p) (f p) t *
    (((G p).elim 0 id - RiemannRochEichler_functionLocal hE G (f p) t) *
      η ⟨p, b4cov_lineEquiv hE 1⟩)
  let U := fun t ↦ ((G p).elim 0 id - RiemannRochEichler_functionLocal hE G (f p) t) *
    η ⟨p, b4cov_lineEquiv hE 1⟩
  have hU : AnalyticAt ℂ U 0 :=
    (analyticAt_const.sub (RiemannRochEichler_functionLocal_analytic hE G (f p) hGe)).mul analyticAt_const
  have hR : MeromorphicAt R 0 := ((K p).property.2 (f p)).mul hU.meromorphicAt
  have hRo : (-1 : WithTop ℤ) ≤ meromorphicOrderAt R 0 := by
    change (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) (f p) * U) 0
    rw [meromorphicOrderAt_mul ((K p).property.2 (f p)) hU.meromorphicAt]
    simpa only [add_zero] using add_le_add (hK p hp hpe) hU.meromorphicOrderAt_nonneg
  have hRT : MeromorphicAt (R ∘ T) 0 := (hT0.symm ▸ hR).comp_analyticAt hTa
  have hRTo : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (R ∘ T) 0 := by
    rw [meromorphicOrderAt_comp_of_deriv_ne_zero hTa hTd, hT0]
    exact hRo
  have heval : (fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p 0)
      =ᶠ[𝓝[≠] 0] R ∘ T := by
    have he := RiemannRochEichler_chart_scaled_evaluation_germ hE S hS K G
      (fun r ↦ η ⟨r, b4cov_lineEquiv hE 1⟩) (fun y ↦ (F y).1) hF (f p) p hp
    filter_upwards [ht he] with z hz
    rw [RiemannRochEichler_loc_zero]
    exact hz.trans (mul_assoc _ _ _)
  have hNo : (-1 : WithTop ℤ) ≤ meromorphicOrderAt N 0 := by
    rw [show N = (fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p z) * deriv T from rfl,
      meromorphicOrderAt_mul
        (RiemannRochEichler_modified_graph_meromorphic hE S hS W hw ha hz K G
          (fun r ↦ η ⟨r, b4cov_lineEquiv hE 1⟩) F hF (f p) p T hTa hT0)
        hTa.deriv.meromorphicAt]
    simpa only [add_zero] using add_le_add hB.1 hTa.deriv.meromorphicOrderAt_nonneg
  have hNr : residue N 0 = residue R 0 := by
    change residue ((fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p z) * deriv T) 0 = _
    rw [RiemannRochEichler_residue_mul_analytic
      (RiemannRochEichler_modified_graph_meromorphic hE S hS W hw ha hz K G
        (fun r ↦ η ⟨r, b4cov_lineEquiv hE 1⟩) F hF (f p) p T hTa hT0) hB.1 hTa.deriv,
      hB.2, residue_congr_nhdsNE heval]
    have hr := RiemannRochEichler_residue_mul_analytic hRT hRTo hTa.deriv
    have hpull := RiemannRochEichler_simple_pole_pullback hR hRo hTa hT0 hTd
    exact hr.symm.trans hpull
  have hGa : AnalyticAt ℂ (fun z ↦ (G (k z)).elim 0 id - (G (f (k z))).elim 0 id) 0 :=
    (RiemannRochEichler_functionLocal_analytic hE G p hGp).sub
      (RiemannRochEichler_scalar_pullback_analytic hE (fun x ↦ (G x).elim 0 id) f hf p
        (RiemannRochEichler_functionLocal_analytic hE G (f p) hGe))
  have hk0 : k 0 = p := by simp [k, extChartAt_to_inv]
  have hG0 : (G (k 0)).elim 0 id - (G (f (k 0))).elim 0 id ≠ 0 := by
    rw [hk0]
    exact sub_ne_zero.mpr hsep
  have hG : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (G (k z)).elim 0 id ≠ (G (f (k z))).elim 0 id :=
    (hGa.continuousAt.eventually_ne hG0).filter_mono nhdsWithin_le_nhds |>.mono
      (fun z hz ↦ sub_ne_zero.mp hz)
  have hη : ∀ᶠ z in 𝓝[≠] (0 : ℂ), HurwitzPrymRR_loc hE η p z ≠ 0 :=
    (hηa.continuousAt.eventually_ne hη0).filter_mono nhdsWithin_le_nhds
  have hD : AnalyticAt ℂ D 0 := hηa.mul hGa
  have hD0 : D 0 ≠ 0 := mul_ne_zero hη0 hG0
  have hDo : meromorphicOrderAt D 0 = 0 := by
    rw [hD.meromorphicOrderAt_eq, hD.analyticOrderAt_eq_zero.mpr hD0]
    rfl
  have hpoints : ∀ᶠ z in 𝓝[≠] (0 : ℂ), k z ∈ Sᶜ ∧ f (k z) ∈ Sᶜ ∧ k z ≠ f (k z) := by
    filter_upwards [RiemannRochEichler_coordinate_avoid_finite hE (S ∪ f ⁻¹' S)
      (hS.union (Set.Finite.preimage hfi.injOn hS)) p, hG] with z hz hg
    refine ⟨fun h ↦ hz (Or.inl h), fun h ↦ hz (Or.inr h), ?_⟩
    exact fun h ↦ hg (congrArg (fun x ↦ (G x).elim 0 id) h)
  have he := RiemannRochEichler_graph_modified_product_charts hE (fun x ↦ (K x).1)
    (fun y ↦ (F y).1) (fun x ↦ (K x).property.1) (fun y ↦ (hw (F y)).1)
    η η.property.1 (fun x ↦ (G x).elim 0 id) Sᶜ
    (fun x hx y hy hxy ↦ by simpa only [RiemannRochEichler_loc_zero] using hF y hy x hx hxy)
    f hf p (f p) rfl hpoints
  have hc := RiemannRochEichler_graph_coordinates hE f hf p (f p) rfl
  suffices heq : N / D =ᶠ[𝓝[≠] (0 : ℂ)] HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p by
    rw [← residue_congr_nhdsNE heq]
    have hr := RiemannRochEichler_residue_mul_analytic hN hNo (hD.inv hD0)
    change residue (fun z ↦ N z * (D z)⁻¹) 0 = residue N 0 * (D 0)⁻¹ at hr
    change residue (fun z ↦ N z * (D z)⁻¹) 0 = _
    rw [hr, hNr]
    have hRres : residue R 0 = residue (HurwitzPrymRR_loc hE (K p) (f p)) 0 * U 0 :=
      RiemannRochEichler_residue_mul_analytic ((K p).property.2 (f p)) (hK p hp hpe) hU
    rw [hRres]
    have hU0 : U 0 = D 0 := by
      dsimp only [U, D, RiemannRochEichler_functionLocal]
      rw [hk0]
      simp only [map_zero, add_zero, extChartAt_to_inv, RiemannRochEichler_loc_zero]
      ring
    rw [hU0, mul_assoc, mul_inv_cancel₀ hD0, mul_one]
  filter_upwards [he, nhdsWithin_le_nhds hc, hη, hG] with z he hc hη hg
  have hdn : D z ≠ 0 := mul_ne_zero hη (sub_ne_zero.mpr hg)
  change N z / D z = _
  change N z = _ at he
  change j (T z) = f (k z) at hc
  change N z = HurwitzPrymRR_loc hE
    (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
      ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p z *
    (HurwitzPrymRR_loc hE η p z * ((G (k z)).elim 0 id - (G (j (T z))).elim 0 id)) at he
  rw [hc] at he
  change N z = _ * D z at he
  rw [he, mul_div_cancel_right₀ _ hdn]


/-- The normalized graph differential has residue one over the reference point. -/
lemma RiemannRochEichler_normalized_graph_reference_residue
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (ha : Function.Injective a) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (q : C) (hq : q ∉ Set.range a)
    (K : C → b4c_MeroForm E C hE)
    (hK : ∀ p, p ∉ Set.range a → p ≠ q →
      b4c_res (hE := hE) (K p) p = -1 ∧ b4c_res (hE := hE) (K p) q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → AnalyticAt ℂ (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0)
    (f : C ≃ₜ C) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f)
    (p : C) (hp : p ∉ Set.range a) (hpq : p ≠ q)
    (hfq : f p = q) :
    residue (HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p) 0 = 1 := by
  classical
  have hfp : f p ≠ p := fun h ↦ hpq (h.symm.trans hfq)
  have hnorm : ∀ p, p ∉ Set.range a → p ≠ q →
      b4c_res (hE := hE) (K p) p = -1 ∧ b4c_res (hE := hE) (K p) q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE (K p) (a i)) 0) ∧
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0 := by
    intro p hp hpq
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hK p hp hpq
    exact ⟨h₁, h₂, h₃, fun x hxp hxq ↦ (h₄ x hxp hxq).meromorphicOrderAt_nonneg,
      fun i ↦ h₄ (a i) (fun h ↦ hp ⟨i, h⟩) (fun h ↦ hq ⟨i, h⟩), h₅⟩
  obtain ⟨G, η, S, N, M, hAS, hGp, hGe, hηa, hη0, hpS, hGo, hGout, hηo, hηout⟩ :=
    RiemannRochEichler_off_diagonal_kernel_data hE (Set.range a ∪ {q})
      ((Set.finite_range a).union (Set.finite_singleton q)) p (f p) hfp.symm
  have hSa : ∀ i, a i ∈ S := fun i ↦ hAS (Or.inl ⟨i, rfl⟩)
  have hSq : q ∈ S := hAS (Or.inr rfl)
  have hpout : p ∉ S := hpS (fun h ↦ h.elim hp hpq)
  have hFA (y : C) (hy : y ∉ S) : y ∉ Set.range a := by
    rintro ⟨i, rfl⟩
    exact hy (hSa i)
  have hFq (y : C) (hy : y ∉ S) : y ≠ q := fun he ↦ hy (he ▸ hSq)
  obtain ⟨W, hfin, F, hW, hrep, _⟩ :=
    RiemannRochEichler_joint_modified_kernel_family hE a ha b hb q hq K hK
      S hSa hSq G N M hGo hGout η hηo hηout
  letI : Module.Finite ℂ W := hfin
  have hF : ∀ y ∉ S, ∀ r ∉ S, r ≠ y →
      (F y).1 ⟨r, b4cov_lineEquiv hE 1⟩ = HurwitzPrymRR_loc hE (K r) y 0 *
        ((G r).elim 0 id - (G y).elim 0 id) * η ⟨r, b4cov_lineEquiv hE 1⟩ := by
    intro y hy r hr hry
    have hv := RiemannRochEichler_modified_representative_value hE a ha b hb q y hq
      (hFA y hy) (hFq y hy) K hnorm r (hFA r hr) (hFq r hr) hry G (hGout r hr)
      η (hηout r hr) (F y).1 ((hW _ (F y).property).2.1 r hr) (hrep y hy r)
    rw [RiemannRochEichler_residue_germ_value
      ((hK r (hFA r hr) (hFq r hr)).2.2.2.1 y (Ne.symm hry) (hFq y hy))
      Filter.EventuallyEq.rfl] at hv
    exact hv
  have hr := RiemannRochEichler_graph_evaluation_residue hE (S : Set C) S.finite_toSet W
    (fun w ↦ (hW w.1 w.property).1) (fun w ↦ (hW w.1 w.property).2.1)
    (fun w ↦ (hW w.1 w.property).2.2) K G η F hF f hf f.injective p hpout hηa hη0
    (by rw [hGp]; exact OnePoint.coe_ne_infty _) (by rw [hGe]; exact OnePoint.coe_ne_infty _)
    (by rw [hGp, hGe]; exact zero_ne_one)
    (fun r hr hre ↦ (hK r (hFA r hr) (hFq r hr)).2.2.1 (f p))
  rw [hr, hfq]
  exact (hK p hp hpq).2.1


/-- Regularity on the family image suffices for a modified graph numerator without a pole. -/
lemma RiemannRochEichler_modified_graph_nonneg_of_image [T1Space C]
    (hE : Module.finrank ℂ E = 1) (S : Set C) (hS : S.Finite)
    (W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ)) [Module.Finite ℂ W]
    (hw : ∀ w : W, b4c_IsMeroForm hE w.1)
    (ha : ∀ w : W, ∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE w.1 p) 0)
    (hz : ∀ w : W, ∀ p ∈ S, ∀ u, w.1 ⟨p, u⟩ = 0)
    (K : C → b4c_MeroForm E C hE) (G : b4c_MeroFun E C) (β : C → ℂ)
    (F : C → W)
    (hF : ∀ y ∉ S, ∀ r ∉ S, r ≠ y →
      (F y).1 ⟨r, b4cov_lineEquiv hE 1⟩ = HurwitzPrymRR_loc hE (K r) y 0 *
        ((G r).elim 0 id - (G y).elim 0 id) * β r)
    (e p : C) (himage : ∀ y, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F y).1 p) 0) (hG : G e ≠ OnePoint.infty)
    (hK : ∀ r ∉ S, r ≠ e → AnalyticAt ℂ (HurwitzPrymRR_loc hE (K r) e) 0)
    (T : ℂ → ℂ) (hT : AnalyticAt ℂ T 0) (hT0 : T 0 = 0) :
    let j := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
      (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
    let d := fun t ↦ deriv (b4cov_transport hE hE
      (b4cov_expr E E (id : C → C) (j t) e) (extChartAt 𝓘(ℂ, E) (j t) (j t))) 0
    0 ≤ meromorphicOrderAt
      (fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p z) 0 := by
  let j := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
    (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
  let d := fun t ↦ deriv (b4cov_transport hE hE
    (b4cov_expr E E (id : C → C) (j t) e) (extChartAt 𝓘(ℂ, E) (j t) (j t))) 0
  let A : ℂ → W := fun z ↦ (d (T z))⁻¹ • F (j (T z))
  let ev : {r : C // r ∉ S ∪ {e}} → Module.Dual ℂ W :=
    fun r ↦ (LinearMap.proj ⟨r.1, b4cov_lineEquiv hE 1⟩).comp W.subtype
  have hsep : ∀ w : W, (∀ r, ev r w = 0) → w = 0 := by
    intro w he
    apply Subtype.ext
    apply RiemannRochEichler_evaluations_separate_off_finite hE w.1 (hw w).1 S {e} hS
      (Set.finite_singleton e) (ha w) (hz w)
    intro r hr
    exact he ⟨r, hr⟩
  let J : W →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun w ↦ HurwitzPrymRR_loc hE w.1 p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcoords (r : {r : C // r ∉ S ∪ {e}}) :
      MeromorphicAt (fun z ↦ ev r (A z)) 0 ∧
      0 ≤ meromorphicOrderAt (fun z ↦ ev r (A z)) 0 := by
    have hrS : r.1 ∉ S := fun h ↦ r.2 (Or.inl h)
    have hre : r.1 ≠ e := fun h ↦ r.2 (Or.inr h)
    let B := fun t ↦ (d t)⁻¹ * (F (j t)).1 ⟨r.1, b4cov_lineEquiv hE 1⟩
    have hm : MeromorphicAt B 0 := RiemannRochEichler_chart_scaled_evaluation_meromorphic
      hE S hS K G β (fun y ↦ (F y).1) hF e r.1 hrS
    have he := RiemannRochEichler_chart_scaled_evaluation_germ
      hE S hS K G β (fun y ↦ (F y).1) hF e r.1 hrS
    have hreg : AnalyticAt ℂ (fun t ↦ HurwitzPrymRR_loc hE (K r.1) e t *
        ((G r.1).elim 0 id - RiemannRochEichler_functionLocal hE G e t) * β r.1) 0 :=
      ((hK r.1 hrS hre).mul (analyticAt_const.sub
        (RiemannRochEichler_functionLocal_analytic hE G e hG))).mul analyticAt_const
    have ho : 0 ≤ meromorphicOrderAt B 0 := by
      rw [meromorphicOrderAt_congr he]
      exact hreg.meromorphicOrderAt_nonneg
    have hmT : MeromorphicAt B (T 0) := hT0.symm ▸ hm
    have hoT : 0 ≤ meromorphicOrderAt B (T 0) := hT0.symm ▸ ho
    exact ⟨hmT.comp_analyticAt hT, RiemannRochEichler_nonneg_order_comp hmT hT hoT⟩
  apply RiemannRochEichler_graph_order_bound_of_image ev hsep J A 0 0
    (fun r ↦ (hcoords r).1) (fun r ↦ (hcoords r).2)
    (fun z ↦ ((hw (F (j (T z)))).2 p).const_smul ((d (T z))⁻¹))
  intro z
  change 0 ≤ meromorphicOrderAt
    ((fun _ : ℂ ↦ (d (T z))⁻¹) * HurwitzPrymRR_loc hE (F (j (T z))).1 p) 0
  rw [meromorphicOrderAt_mul analyticAt_const.meromorphicAt ((hw _).2 p)]
  exact add_nonneg analyticAt_const.meromorphicOrderAt_nonneg (himage _)

end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
