module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part11Part1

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

/-- At a fixed regular point, normalized third-kind coefficients are represented by one meromorphic function. -/
lemma RiemannRochEichler_normalized_coefficient_representation
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (ha : Function.Injective a) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (q y : C) (hq : q ∉ Set.range a) (hy : y ∉ Set.range a) (hyq : y ≠ q) :
    ∃ f : b4c_MeroFun E C,
      residue (RiemannRochEichler_functionLocal hE f y) 0 ≠ 0 ∧
      ∀ (p : C), p ∉ Set.range a → p ≠ q → p ≠ y →
      ∀ (w : b4c_MeroForm E C hE),
      b4c_res (hE := hE) w p = -1 → b4c_res (hE := hE) w q = 1 →
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0) →
      (∀ x, x ≠ p → x ≠ q → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0) →
      (∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE w (a i)) 0) →
      (∀ i, w ⟨a i, b4cov_lineEquiv hE 1⟩ = 0) →
      residue (fun z ↦ HurwitzPrymRR_loc hE w y z / z) 0 =
        ((f p).elim 0 id - (f q).elim 0 id) /
          residue (RiemannRochEichler_functionLocal hE f y) 0 := by
  obtain ⟨f, _, hfo, hfout, hr⟩ := RiemannRochEichler_function_with_extra_pole hE a ha b hb y hy
  refine ⟨f, hr, ?_⟩
  intro p hp hpq hpy w hwp hwq hwo hwout hwa hwz
  have hfp := (RiemannRochEichler_functionLocal_nonneg_iff hE f p).mp (hfout p hp hpy)
  have hfq := (RiemannRochEichler_functionLocal_nonneg_iff hE f q).mp (hfout q hq (Ne.symm hyq))
  have he := RiemannRochEichler_third_kind_reciprocity hE a p q y hpq (Ne.symm hpy) hyq
    f w hfp hfq hfo hfout hwp hwq hwo hwout hwa hwz
  apply (eq_div_iff hr).mpr
  simpa only [mul_comm] using he


/-- Finite changes of scalar surface functions preserve their punctured centred coordinate germs. -/
lemma RiemannRochEichler_scalar_loc_congr_off_finite [T1Space C]
    (hE : Module.finrank ℂ E = 1) (S : Set C) (hS : S.Finite)
    (f g : C → ℂ) (he : ∀ x ∉ S, f x = g x) (p : C) :
    (fun z ↦ f ((extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) =ᶠ[𝓝[≠] 0]
    (fun z ↦ g ((extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) := by
  have ha : ∀ᶠ x in 𝓝[≠] p, x ∉ S := by
    have hs : (S \ {p})ᶜ ∈ 𝓝 p :=
      hS.sdiff.isClosed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)
    have hs' : ∀ᶠ x in 𝓝 p, x ∉ S \ {p} := hs
    filter_upwards [hs'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxp
    exact fun h ↦ hx ⟨h, hxp⟩
  filter_upwards [RiemannRochEichler_inverse_coordinate_punctured hE p ha] with z hz
  exact he _ hz


/-- Normalized third-kind coefficients at a fixed regular point vary meromorphically with the pole. -/
lemma RiemannRochEichler_normalized_parameter_meromorphic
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
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0) (r : C) :
    MeromorphicAt (fun t ↦ residue (fun z ↦
      HurwitzPrymRR_loc hE
        (K ((extChartAt 𝓘(ℂ, E) r).symm
          (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) y z / z) 0) 0 := by
  obtain ⟨f, hr, hf⟩ := RiemannRochEichler_normalized_coefficient_representation hE a ha b hb
    q y hq hy hyq
  let S := Set.range a ∪ ({q, y} : Set C)
  have hS : S.Finite := (Set.finite_range a).union (Set.toFinite _)
  have he : ∀ p ∉ S,
      residue (fun z ↦ HurwitzPrymRR_loc hE (K p) y z / z) 0 =
        ((f p).elim 0 id - (f q).elim 0 id) /
          residue (RiemannRochEichler_functionLocal hE f y) 0 := by
    intro p hp
    have hpA : p ∉ Set.range a := fun h ↦ hp (Or.inl h)
    have hpq : p ≠ q := fun h ↦ hp (Or.inr (Or.inl h))
    have hpy : p ≠ y := fun h ↦ hp (Or.inr (Or.inr h))
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hK p hpA hpq
    exact hf p hpA hpq hpy (K p) h₁ h₂ h₃ h₄ h₅ h₆
  have hloc := RiemannRochEichler_scalar_loc_congr_off_finite hE S hS _ _ he r
  have hm : MeromorphicAt (fun t ↦
      (RiemannRochEichler_functionLocal hE f r t - (f q).elim 0 id) /
        residue (RiemannRochEichler_functionLocal hE f y) 0) 0 :=
    ((RiemannRochEichler_fun_loc_meromorphic hE f r).sub (MeromorphicAt.const _ _)).div
      (MeromorphicAt.const _ _)
  exact hm.congr hloc.symm


/-- A normalized family can be chosen analytic away from its two poles with meromorphic parameter coefficients. -/
lemma RiemannRochEichler_regular_kernel_family
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (ha : Function.Injective a) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (q : C) (hq : q ∉ Set.range a) :
    ∃ K : C → b4c_MeroForm E C hE,
      (∀ p, p ∉ Set.range a → p ≠ q →
        b4c_res (hE := hE) (K p) p = -1 ∧ b4c_res (hE := hE) (K p) q = 1 ∧
        (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
        (∀ x, x ≠ p → x ≠ q → AnalyticAt ℂ (HurwitzPrymRR_loc hE (K p) x) 0) ∧
        ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0) ∧
      ∀ y, y ∉ Set.range a → y ≠ q → ∀ r,
        MeromorphicAt (fun t ↦ residue (fun z ↦
          HurwitzPrymRR_loc hE
            (K ((extChartAt 𝓘(ℂ, E) r).symm
              (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) y z / z) 0) 0 := by
  classical
  let w₀ : b4c_MeroForm E C hE := ⟨fun _ ↦ 0, by
    constructor
    · intro x c u v
      simp
    · intro x
      exact analyticAt_const.meromorphicAt⟩
  have hex (p : C) : ∃ w : b4c_MeroForm E C hE,
      p ∉ Set.range a → p ≠ q →
      b4c_res (hE := hE) w p = -1 ∧ b4c_res (hE := hE) w q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → AnalyticAt ℂ (HurwitzPrymRR_loc hE w x) 0) ∧
      ∀ i, w ⟨a i, b4cov_lineEquiv hE 1⟩ = 0 := by
    by_cases hp : p ∉ Set.range a
    · by_cases hpq : p ≠ q
      · obtain ⟨w, hw⟩ := RiemannRochEichler_regular_third_kind hE a b hb p q hpq
          (fun i h ↦ hp ⟨i, h⟩) (fun i h ↦ hq ⟨i, h⟩)
        exact ⟨w, fun _ _ ↦ hw⟩
      · exact ⟨w₀, fun _ h ↦ (hpq h).elim⟩
    · exact ⟨w₀, fun h _ ↦ (hp h).elim⟩
  choose K hK using hex
  refine ⟨K, hK, ?_⟩
  intro y hy hyq r
  apply RiemannRochEichler_normalized_parameter_meromorphic hE a ha b hb q y hq hy hyq K _ r
  intro p hp hpq
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hK p hp hpq
  exact ⟨h₁, h₂, h₃, fun x hxp hxq ↦ (h₄ x hxp hxq).meromorphicOrderAt_nonneg,
    fun i ↦ h₄ (a i) (fun h ↦ hp ⟨i, h⟩) (fun h ↦ hq ⟨i, h⟩), h₅⟩


/-- Riemann--Roch supplies a nonconstant meromorphic function whose only pole is a prescribed point. -/
lemma RiemannRochEichler_function_with_single_pole
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (q : C) :
    ∃ f : b4c_MeroFun E C, (∃ x y, f x ≠ f y) ∧ f q = OnePoint.infty ∧
      (∀ x, x ≠ q → f x ≠ OnePoint.infty) ∧
      ∀ x, -((Module.finrank ℂ (b3_HolForm E C) + 1 : ℕ) : ℤ) ≤ b4c_ord E f x := by
  classical
  let m := Module.finrank ℂ (b3_HolForm E C) + 1
  let D : C →₀ ℤ := Finsupp.single q (m : ℤ)
  have hdeg : (Module.finrank ℂ (b3_HolForm E C) : ℤ) + 1 ≤ b4c_deg D := by
    have he : b4c_deg D = (m : ℤ) := by simp [D, b4c_deg]
    rw [he]
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact le_rfl
  obtain ⟨f, hnc, hf, ho⟩ := RiemannRochEichler_meroFun_of_large_degree hE D hdeg
  have hout (x : C) (hx : x ≠ q) : f x ≠ OnePoint.infty := by
    apply hf x
    simp only [Finsupp.mem_support_iff, not_not]
    exact Finsupp.single_eq_of_ne hx
  have hq : f q = OnePoint.infty := by
    obtain ⟨x, hx⟩ := b4cov_surjective (by simp : Module.finrank ℂ ℂ = 1)
      f f.property.1 hnc OnePoint.infty
    by_cases hxq : x = q
    · simpa only [hxq] using hx
    · exact (hout x hxq hx).elim
  refine ⟨f, hnc, hq, hout, ?_⟩
  intro x
  have hb : D x ≤ (m : ℤ) := by
    by_cases hx : x = q
    · subst x
      simp [D]
    · rw [show D x = 0 from Finsupp.single_eq_of_ne hx]
      exact Int.natCast_nonneg m
  have := ho x
  change -(m : ℤ) ≤ b4c_ord E f x
  omega


/-- Centred source and target coordinates intertwine a holomorphic map near the source centre. -/
lemma RiemannRochEichler_graph_coordinates
    (hE : Module.finrank ℂ E = 1) (f : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (p e : C) (hfp : f p = e) :
    let k := fun z ↦ (extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
    let j := fun z ↦ (extChartAt 𝓘(ℂ, E) e).symm
      (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE z)
    let T := b4cov_transport hE hE (b4cov_expr E E f p e) (extChartAt 𝓘(ℂ, E) p p)
    (fun z ↦ j (T z)) =ᶠ[𝓝 0] (fun z ↦ f (k z)) := by
  let φ := extChartAt 𝓘(ℂ, E) p
  let ψ := extChartAt 𝓘(ℂ, E) e
  let j := fun z ↦ ψ.symm (ψ e + b4cov_lineEquiv hE z)
  let k := fun z ↦ φ.symm (φ p + b4cov_lineEquiv hE z)
  let T := b4cov_transport hE hE (b4cov_expr E E f p e) (φ p)
  have hes : e ∈ ψ.source := mem_extChartAt_source e
  have hps : p ∈ φ.source := mem_extChartAt_source p
  have hkp : k 0 = p := by simp [k, φ]
  have hlin : ContinuousAt (fun z : ℂ ↦ φ p + b4cov_lineEquiv hE z) 0 :=
    continuous_const.continuousAt.add (b4cov_lineEquiv hE).continuous.continuousAt
  have hk : ContinuousAt k 0 := by
    apply ((continuousOn_extChartAt_symm p).continuousAt _).comp hlin
    apply (isOpen_extChartAt_target p).mem_nhds
    simpa only [map_zero, add_zero] using mem_extChartAt_target p
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ),
      φ p + b4cov_lineEquiv hE z ∈ φ.target ∧ f (k z) ∈ ψ.source := by
    have h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), φ p + b4cov_lineEquiv hE z ∈ φ.target :=
      hlin.preimage_mem_nhds
        (by simpa only [map_zero, add_zero] using (isOpen_extChartAt_target p).mem_nhds (φ.map_source hps))
    have h₂ : ∀ᶠ z in 𝓝 (0 : ℂ), f (k z) ∈ ψ.source :=
      (hf.continuous.continuousAt.comp hk).preimage_mem_nhds
        (by change ψ.source ∈ 𝓝 (f (k 0)); rw [hkp, hfp]; exact (isOpen_extChartAt_source e).mem_nhds hes)
    exact h₁.and h₂
  filter_upwards [hnear] with z hn
  have hT : T z = (b4cov_lineEquiv hE).symm (ψ (f (k z)) - ψ e) := by
    change (b4cov_lineEquiv hE).symm (ψ (f (k z))) -
      (b4cov_lineEquiv hE).symm (ψ (f (φ.symm (φ p)))) = _
    rw [φ.left_inv hps, hfp, map_sub]
  have hkT : j (T z) = f (k z) := by
    rw [hT]
    dsimp only [j]
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, ψ.left_inv hn.2]
  exact hkT


/-- Locally meromorphic scalar functions remain locally meromorphic after holomorphic pullback. -/
lemma RiemannRochEichler_scalar_pullback_meromorphic
    (hE : Module.finrank ℂ E = 1) (u : C → ℂ)
    (hu : ∀ p, MeromorphicAt (fun z ↦ u ((extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) 0)
    (f : C → C) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (p : C) :
    MeromorphicAt (fun z ↦ u (f ((extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)))) 0 := by
  let T := b4cov_transport hE hE (b4cov_expr E E f p (f p)) (extChartAt 𝓘(ℂ, E) p p)
  have hTa : AnalyticAt ℂ T 0 := by
    apply b4cov_transport_analyticAt
    apply b4cov_analyticAt_chart f hf p (f p) _ (mem_extChartAt_target p)
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source (f p)
  have hT0 : T 0 = 0 := b4cov_transport_zero _ _ _ _
  have hm := hu (f p)
  rw [← hT0] at hm
  have hc := hm.comp_analyticAt hTa
  apply hc.congr
  filter_upwards [nhdsWithin_le_nhds (RiemannRochEichler_graph_coordinates hE f hf p (f p) rfl)] with z hz
  exact congrArg u hz


/-- Analytic scalar germs pull back analytically in centred coordinates. -/
lemma RiemannRochEichler_scalar_pullback_analytic
    (hE : Module.finrank ℂ E = 1) (u : C → ℂ)
    (f : C → C) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (p : C)
    (hu : AnalyticAt ℂ (fun z ↦ u ((extChartAt 𝓘(ℂ, E) (f p)).symm
      (extChartAt 𝓘(ℂ, E) (f p) (f p) + b4cov_lineEquiv hE z))) 0) :
    AnalyticAt ℂ (fun z ↦ u (f ((extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)))) 0 := by
  let T := b4cov_transport hE hE (b4cov_expr E E f p (f p)) (extChartAt 𝓘(ℂ, E) p p)
  have hTa : AnalyticAt ℂ T 0 := by
    apply b4cov_transport_analyticAt
    apply b4cov_analyticAt_chart f hf p (f p) _ (mem_extChartAt_target p)
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source (f p)
  have hT0 : T 0 = 0 := b4cov_transport_zero _ _ _ _
  have hm := hu
  rw [← hT0] at hm
  have hc := hm.comp hTa
  apply hc.congr
  filter_upwards [RiemannRochEichler_graph_coordinates hE f hf p (f p) rfl] with z hz
  exact congrArg u hz


/-- Sphere inversion agrees with inversion of the scalar representative, including zero and infinity. -/
lemma RiemannRochEichler_inversion_value (p : OnePoint ℂ) :
    (b4cov_sphInv p).elim 0 id = ((p.elim 0 id : ℂ))⁻¹ := by
  cases p using OnePoint.rec with
  | infty => simp only [b4cov_sphInv_infty]; exact inv_zero.symm
  | coe z =>
    by_cases hz : z = 0
    · subst z
      rw [b4cov_sphInv_zero]
      exact inv_zero.symm
    · rw [b4cov_sphInv_coe hz]
      rfl


/-- A nonzero residue at a pole of order at most one forces order exactly minus one. -/
lemma RiemannRochEichler_simple_pole_order {f : ℂ → ℂ} {a : ℂ}
    (ho : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f a) (hr : residue f a ≠ 0) :
    meromorphicOrderAt f a = -1 := by
  have hn : meromorphicOrderAt f a < 0 := lt_of_not_ge
    (fun h ↦ hr (residue_eq_zero_of_meromorphicOrderAt_nonneg h))
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hn.ne_top
  have hmneg : m < 0 := by simpa [← hm] using hn
  have hc : (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) := by norm_cast
  rw [hc, ← hm] at ho
  have hmbound : (-1 : ℤ) ≤ m := WithTop.coe_le_coe.mp ho
  have he : m = -1 := by omega
  rw [← hm, he, hc]


/-- An analytic germ of meromorphic order one has nonzero derivative. -/
lemma RiemannRochEichler_order_one_derivative {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (ho : meromorphicOrderAt f a = 1) : deriv f a ≠ 0 := by
  have hd : meromorphicOrderAt (deriv f) a = ((0 : ℤ) : WithTop ℤ) := by
    simpa using meromorphicOrderAt_deriv_eq_sub_one (f := f) (x := a) (n := 1)
      (by norm_num) (by simpa using ho)
  obtain ⟨g, hg, hgz, he⟩ := (meromorphicOrderAt_eq_int_iff hf.deriv.meromorphicAt).mp hd
  simp only [zpow_zero, one_smul] at he
  have hv := (hf.deriv.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hg.continuousAt).mp he |>.self_of_nhds
  exact fun h ↦ hgz (hv.symm.trans h)


/-- Every point has a global meromorphic function that is a local analytic coordinate there. -/
lemma RiemannRochEichler_unramified_function
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (p : C) :
    ∃ g : b4c_MeroFun E C, (∃ x y, g x ≠ g y) ∧ g p = (0 : ℂ) ∧
      AnalyticAt ℂ (RiemannRochEichler_functionLocal hE g p) 0 ∧
      deriv (RiemannRochEichler_functionLocal hE g p) 0 ≠ 0 := by
  classical
  obtain ⟨ι, a, b, hι, ha, havoid, hb⟩ :=
    RiemannRochEichler_normalized_basis_away hE ({p} : Set C) (Set.finite_singleton p)
  letI : Finite ι := hι
  letI : Fintype ι := Fintype.ofFinite ι
  have hp : p ∉ Set.range a := by
    rintro ⟨i, hi⟩
    exact havoid i (by simpa only [Set.mem_singleton_iff] using hi)
  obtain ⟨f, hfp, ho, _, hr⟩ := RiemannRochEichler_function_with_extra_pole hE a ha b hb p hp
  let g : b4c_MeroFun E C := ⟨b4cov_sphInv ∘ f,
    RiemannRochTop_sphere_inversion_holomorphic.comp f.property.1,
    p, by
      change b4cov_sphInv (f p) ≠ OnePoint.infty
      rw [hfp, b4cov_sphInv_infty]
      exact OnePoint.coe_ne_infty 0⟩
  have hgp : g p = (0 : ℂ) := by
    change b4cov_sphInv (f p) = (0 : ℂ)
    rw [hfp, b4cov_sphInv_infty]
  have hg : AnalyticAt ℂ (RiemannRochEichler_functionLocal hE g p) 0 :=
    RiemannRochEichler_functionLocal_analytic hE g p (by rw [hgp]; exact OnePoint.coe_ne_infty 0)
  have he : RiemannRochEichler_functionLocal hE g p =
      (RiemannRochEichler_functionLocal hE f p)⁻¹ := by
    funext z
    exact RiemannRochEichler_inversion_value _
  have horder : meromorphicOrderAt (RiemannRochEichler_functionLocal hE g p) 0 = 1 := by
    rw [he, meromorphicOrderAt_inv, RiemannRochEichler_simple_pole_order (ho p) hr]
    simp
  have hnc : ∃ x y, g x ≠ g y := by
    obtain ⟨z, hz⟩ := f.property.2
    refine ⟨p, z, ?_⟩
    intro heq
    have h : f p = f z := b4cov_sphInv_involutive.injective heq
    exact hz (h.symm.trans hfp)
  exact ⟨g, hnc, hgp, hg, RiemannRochEichler_order_one_derivative hg horder⟩


/-- A global meromorphic differential can be made analytic and nonzero at any prescribed point. -/
lemma RiemannRochEichler_local_unit_form
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (p : C) :
    ∃ η : b4c_MeroForm E C hE,
      AnalyticAt ℂ (HurwitzPrymRR_loc hE η p) 0 ∧ HurwitzPrymRR_loc hE η p 0 ≠ 0 := by
  obtain ⟨w, _, hw⟩ := b4c_exists_meroForm_aux (C := C) hE
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (RiemannRochEichler_finite_orders hE w hw p)
  obtain ⟨G, _, hGp, hGa, hGd⟩ := RiemannRochEichler_unramified_function hE p
  have hG0 : RiemannRochEichler_functionLocal hE G p 0 = 0 := by
    simp [RiemannRochEichler_functionLocal, hGp]
  have hGo : meromorphicOrderAt (RiemannRochEichler_functionLocal hE G p) 0 = 1 := by
    rw [hGa.meromorphicOrderAt_eq, hGa.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hG0 hGd]
    rfl
  let v : TangentBundle 𝓘(ℂ, E) C → ℂ := fun t ↦ ((G t.1).elim 0 id) ^ (-m) * w t
  have hv : b4c_IsMeroForm hE v := by
    refine ⟨?_, fun r ↦ ((RiemannRochEichler_fun_loc_meromorphic hE G r).zpow (-m)).mul
      (w.property.2 r)⟩
    intro r c u t
    change ((G r).elim 0 id) ^ (-m) * w ⟨r, c • u + t⟩ =
      c * (((G r).elim 0 id) ^ (-m) * w ⟨r, u⟩) + ((G r).elim 0 id) ^ (-m) * w ⟨r, t⟩
    rw [w.property.1 r c u t]
    ring
  have hvo : meromorphicOrderAt (HurwitzPrymRR_loc hE v p) 0 = 0 := by
    change meromorphicOrderAt
      ((RiemannRochEichler_functionLocal hE G p) ^ (-m) * HurwitzPrymRR_loc hE w p) 0 = 0
    rw [meromorphicOrderAt_mul (f := (RiemannRochEichler_functionLocal hE G p) ^ (-m))
      (g := HurwitzPrymRR_loc hE w p) ((RiemannRochEichler_fun_loc_meromorphic hE G p).zpow (-m))
      (w.property.2 p), meromorphicOrderAt_zpow (f := RiemannRochEichler_functionLocal hE G p)
        (RiemannRochEichler_fun_loc_meromorphic hE G p), hGo, ← hm, mul_one]
    exact congrArg (fun z : ℤ ↦ (z : WithTop ℤ)) (neg_add_cancel m)
  obtain ⟨η, he, ha⟩ := RiemannRochEichler_regularize_finite hE ⟨v, hv⟩ {p}
    (Set.finite_singleton p) (by intro r hr; rcases hr with rfl; exact hvo.ge)
  have hηa := ha p rfl
  have hηo : meromorphicOrderAt (HurwitzPrymRR_loc hE η p) 0 = 0 :=
    (meromorphicOrderAt_congr (he p)).trans hvo
  obtain ⟨f, hf, hf0, hef⟩ := (meromorphicOrderAt_eq_int_iff hηa.meromorphicAt).mp hηo
  simp only [zpow_zero, one_smul] at hef
  have hval := (hηa.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hf.continuousAt).mp hef |>.self_of_nhds
  exact ⟨η, hηa, fun h ↦ hf0 (hval.symm.trans h)⟩


/-- A nonzero scalar meromorphic germ stays nonzero throughout a compact connected curve. -/
lemma RiemannRochEichler_scalar_finite_orders
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (u : C → ℂ)
    (hu : ∀ p, MeromorphicAt (fun z ↦ u ((extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) 0)
    (hne : ∃ p, meromorphicOrderAt (fun z ↦ u ((extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) 0 ≠ ⊤) :
    ∀ p, ∀ᶠ z in 𝓝[≠] (0 : ℂ), u ((extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)) ≠ 0 := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨η, hηa, hη0⟩ := RiemannRochEichler_local_unit_form hE q
  let w : TangentBundle 𝓘(ℂ, E) C → ℂ := fun t ↦ u t.1 * η t
  have hw : b4c_IsMeroForm hE w := by
    refine ⟨?_, fun p ↦ (hu p).mul (η.property.2 p)⟩
    intro p c v t
    change u p * η ⟨p, c • v + t⟩ = _
    rw [η.property.1 p c v t]
    change u p * (c * η ⟨p, v⟩ + η ⟨p, t⟩) = c * (u p * η ⟨p, v⟩) + u p * η ⟨p, t⟩
    ring
  have hwq : meromorphicOrderAt (HurwitzPrymRR_loc hE w q) 0 ≠ ⊤ := by
    have he : meromorphicOrderAt (HurwitzPrymRR_loc hE η q) 0 = 0 := by
      rw [hηa.meromorphicOrderAt_eq, hηa.analyticOrderAt_eq_zero.mpr hη0]
      rfl
    change meromorphicOrderAt ((fun z ↦ u ((extChartAt 𝓘(ℂ, E) q).symm
      (extChartAt 𝓘(ℂ, E) q q + b4cov_lineEquiv hE z))) * HurwitzPrymRR_loc hE η q) 0 ≠ ⊤
    rw [meromorphicOrderAt_mul (hu q) (η.property.2 q), he, add_zero]
    exact hq
  intro p
  have hp := RiemannRochEichler_finite_orders hE ⟨w, hw⟩ ⟨q, hwq⟩ p
  have hev := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hw.2 p)).mp hp
  filter_upwards [hev] with z hz
  exact fun h ↦ hz (by change u _ * η _ = 0; rw [h, zero_mul])


/-- A function with one moved pole separates a nonidentity map in every punctured coordinate germ. -/
lemma RiemannRochEichler_graph_separating_function
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (f : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (hne : f ≠ id) :
    ∃ G : b4c_MeroFun E C, (∃ x y, G x ≠ G y) ∧
      ∀ p, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        let x := (extChartAt 𝓘(ℂ, E) p).symm
          (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
        (G x).elim 0 id ≠ (G (f x)).elim 0 id := by
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ q := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨G, hnc, hGq, hGout, _⟩ := RiemannRochEichler_function_with_single_pole hE q
  let u : C → ℂ := fun x ↦ (G x).elim 0 id - (G (f x)).elim 0 id
  have hGf (p : C) : MeromorphicAt (fun z ↦ (G (f ((extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)))).elim 0 id) 0 :=
    RiemannRochEichler_scalar_pullback_meromorphic hE (fun x ↦ (G x).elim 0 id)
      (RiemannRochEichler_fun_loc_meromorphic hE G) f hf p
  have hu (p : C) : MeromorphicAt (fun z ↦ u ((extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) 0 :=
    (RiemannRochEichler_fun_loc_meromorphic hE G p).sub (hGf p)
  have hneq : meromorphicOrderAt (fun z ↦ u ((extChartAt 𝓘(ℂ, E) q).symm
      (extChartAt 𝓘(ℂ, E) q q + b4cov_lineEquiv hE z))) 0 ≠ ⊤ := by
    intro ht
    have he : RiemannRochEichler_functionLocal hE G q =ᶠ[𝓝[≠] 0]
        (fun z ↦ (G (f ((extChartAt 𝓘(ℂ, E) q).symm
          (extChartAt 𝓘(ℂ, E) q q + b4cov_lineEquiv hE z)))).elim 0 id) := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp ht] with z hz
      exact sub_eq_zero.mp hz
    have ha := RiemannRochEichler_scalar_pullback_analytic hE (fun x ↦ (G x).elim 0 id) f hf q
      (RiemannRochEichler_functionLocal_analytic hE G (f q) (hGout (f q) hq))
    have ho : 0 ≤ meromorphicOrderAt (RiemannRochEichler_functionLocal hE G q) 0 := by
      rw [meromorphicOrderAt_congr he]
      exact ha.meromorphicOrderAt_nonneg
    exact (RiemannRochEichler_functionLocal_nonneg_iff hE G q).mp ho hGq
  refine ⟨G, hnc, fun p ↦ ?_⟩
  filter_upwards [RiemannRochEichler_scalar_finite_orders hE u hu ⟨q, hneq⟩ p] with z hz
  exact sub_ne_zero.mp hz


lemma RiemannRochEichler_function_pole_bounds
    [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (f : b4c_MeroFun E C) (hnc : ∃ x y, f x ≠ f y) :
    ∃ (S : Finset C) (N : ℕ), (∀ x, x ∈ S ↔ f x = OnePoint.infty) ∧
      ∀ x, ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt
        (RiemannRochEichler_functionLocal hE f x) 0 := by
  classical
  have hfin := b4cov_fiber_finite hE f f.property.1 hnc OnePoint.infty
  let S := hfin.toFinset
  have hS (x : C) : x ∈ S ↔ f x = OnePoint.infty := by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
  let N := S.sup (fun x ↦ b4_ramIndex E ℂ f x)
  have hf0 : ∃ x, f x ≠ (0 : ℂ) := by
    obtain ⟨x, y, hxy⟩ := hnc
    by_cases hx : f x = (0 : ℂ)
    · exact ⟨y, fun hy ↦ hxy (hx.trans hy.symm)⟩
    · exact ⟨x, hx⟩
  refine ⟨S, N, hS, ?_⟩
  intro x
  rw [← RiemannRochEichler_ord_eq_local hE f hf0 x]
  apply WithTop.coe_le_coe.mpr
  by_cases hx : x ∈ S
  · have hfx := (hS x).mp hx
    have hx0 : f x ≠ (0 : ℂ) := by rw [hfx]; exact OnePoint.infty_ne_coe 0
    rw [b4c_ord, if_neg hx0, if_pos hfx]
    have hi : b4_ramIndex E ℂ f x ≤ N := Finset.le_sup hx
    change -(N : ℤ) ≤ -(b4_ramIndex E ℂ f x : ℤ)
    exact neg_le_neg (Int.ofNat_le.mpr hi)
  · have hfx : f x ≠ OnePoint.infty := fun h ↦ hx ((hS x).mpr h)
    have hn : (0 : ℤ) ≤ b4c_ord E f x := by
      rw [b4c_ord]
      split
      · exact Int.natCast_nonneg _
      · exact le_rfl
    change -(N : ℤ) ≤ b4c_ord E f x
    exact le_trans (neg_nonpos.mpr (Int.natCast_nonneg N)) hn


/-- A differential with a nonzero germ on a compact connected curve has a uniform integer pole bound. -/
lemma RiemannRochEichler_uniform_form_order [T1Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (hw : ∃ p, meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0 ≠ ⊤) :
    ∃ N : ℕ, ∀ p, ((-(N : ℤ)) : WithTop ℤ) ≤
      meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0 := by
  obtain ⟨z, hz⟩ := (b4c_divForm (hE := hE) w).finite_range.bddBelow
  refine ⟨(-z).toNat, ?_⟩
  intro p
  rw [← RiemannRochEichler_divForm_order hE w hw p]
  apply WithTop.coe_le_coe.mpr
  have hp := hz ⟨p, rfl⟩
  by_cases hz0 : 0 ≤ -z
  · have hc : (((-z).toNat : ℕ) : ℤ) = -z := Int.toNat_of_nonneg hz0
    rw [hc]
    change -(-z) ≤ b4c_divForm (hE := hE) w p
    simpa only [neg_neg] using hp
  · have hc : (-z).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [hc]
    simp only [Nat.cast_zero, neg_zero]
    omega


/-- Residues of a linear family of meromorphic germs form a linear functional. -/
def RiemannRochEichler_residueLinearMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : V →ₗ[ℂ] (ℂ → ℂ)) (z : ℂ) (ha : ∀ v, MeromorphicAt (a v) z) :
    V →ₗ[ℂ] ℂ where
  toFun v := residue (a v) z
  map_add' v w := by rw [map_add, residue_add (ha v) (ha w)]
  map_smul' c v := by rw [map_smul, residue_const_smul]; rfl

/-- Vanishing of all bounded principal-part residues removes a meromorphic pole. -/
lemma RiemannRochEichler_principal_parts_remove {f : ℂ → ℂ} (N : ℕ)
    (hf : MeromorphicAt f 0)
    (ho : ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt f 0)
    (hr : ∀ j : Fin N, residue (fun z ↦ z ^ j.val * f z) 0 = 0) :
    0 ≤ meromorphicOrderAt f 0 := by
  by_contra hn
  have hneg : meromorphicOrderAt f 0 < 0 := lt_of_not_ge hn
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hneg.ne_top
  have hmneg : m < 0 := by simpa [← hm] using hneg
  have hmbound : -(N : ℤ) ≤ m := by
    rw [← hm] at ho
    exact WithTop.coe_le_coe.mp ho
  let j := (-m - 1).toNat
  have hj : (j : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
  have hjN : j < N := by omega
  have hp : MeromorphicAt (fun z : ℂ ↦ z ^ j) 0 := (analyticAt_id.pow j).meromorphicAt
  have hpord : meromorphicOrderAt (fun z : ℂ ↦ z ^ j) 0 = (j : WithTop ℤ) := by
    change meromorphicOrderAt ((id : ℂ → ℂ) ^ j) 0 = _
    rw [meromorphicOrderAt_pow analyticAt_id.meromorphicAt, meromorphicOrderAt_id, mul_one]
  have hprod : meromorphicOrderAt ((fun z : ℂ ↦ z ^ j) * f) 0 = -1 := by
    rw [meromorphicOrderAt_mul hp hf, hpord, ← hm]
    change ((j : ℤ) : WithTop ℤ) + (m : WithTop ℤ) = -1
    rw [← WithTop.coe_add, show (j : ℤ) + m = -1 by omega]
    norm_cast
  have hnonneg : 0 ≤ meromorphicOrderAt ((fun z : ℂ ↦ z ^ j) * f) 0 := by
    apply (hp.mul hf).meromorphicOrderAt_nonneg_iff.mpr
    exact (RiemannRochEichler_simple_pole_removable (hp.mul hf)
      (by rw [hprod])).mp (hr ⟨j, hjN⟩)
  rw [hprod] at hnonneg
  have hc : (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) := by norm_cast
  rw [hc] at hnonneg
  have hi : (0 : ℤ) ≤ -1 := WithTop.coe_le_coe.mp hnonneg
  omega


/-- Germ-separated families with uniformly bounded poles on a finite set are finite-dimensional. -/
lemma RiemannRochEichler_bounded_pole_family_finite
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] (TangentBundle 𝓘(ℂ, E) C → ℂ))
    (hF : ∀ v, b4c_IsMeroForm hE (F v)) (S : Finset C) (N : ℕ)
    (ho : ∀ v p, ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F v) p) 0)
    (hout : ∀ v p, p ∉ S → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F v) p) 0)
    (hsep : ∀ v, (∀ p, HurwitzPrymRR_loc hE (F v) p =ᶠ[𝓝[≠] 0] 0) → v = 0) :
    Module.Finite ℂ V := by
  classical
  haveI : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  haveI : Module.Finite ℂ (b3_HolForm E C) := b3Forms_holForm_finiteDimensional hE
  let A (p : S) (j : Fin N) : V →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun v z ↦ z ^ j.val * HurwitzPrymRR_loc hE (F v) p.1 z
      map_add' := by
        intro v w
        funext z
        simp only [map_add, HurwitzPrymRR_loc, b4cov_coef, Pi.add_apply, mul_add]
      map_smul' := by
        intro c v
        funext z
        simp only [map_smul, HurwitzPrymRR_loc, b4cov_coef, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }
  have hA (p : S) (j : Fin N) (v : V) : MeromorphicAt (A p j v) 0 :=
    ((analyticAt_id.pow j.val).meromorphicAt).mul ((hF v).2 p.1)
  let Q : V →ₗ[ℂ] (S → Fin N → ℂ) :=
    LinearMap.pi fun p ↦ LinearMap.pi fun j ↦ RiemannRochEichler_residueLinearMap (A p j) 0 (hA p j)
  let F₀ : Q.ker →ₗ[ℂ] (TangentBundle 𝓘(ℂ, E) C → ℂ) := F.comp Q.ker.subtype
  have hF₀ (v : Q.ker) : b4c_IsMeroForm hE (F₀ v) := hF v.1
  have ho₀ (v : Q.ker) (p : C) : 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F₀ v) p) 0 := by
    by_cases hp : p ∈ S
    · apply RiemannRochEichler_principal_parts_remove N ((hF v.1).2 p) (ho v.1 p)
      intro j
      have hv : Q v.1 = 0 := v.property
      have hj := congrFun (congrFun hv (⟨p, hp⟩ : S)) j
      exact hj
    · exact hout v.1 p hp
  obtain ⟨R, hR⟩ := RiemannRochEichler_linear_regularize hE F₀ hF₀ ho₀
  have hRi : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply Subtype.ext
    apply hsep v.1
    intro p
    have h := hR v p
    rw [hv] at h
    exact h.symm
  haveI : Module.Finite ℂ Q.ker := Module.Finite.of_injective R hRi
  haveI : Module.Finite ℂ (V ⧸ Q.ker) := Q.quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient Q.ker


/-- A differential regular off a set and zero on that set is determined by its punctured germs. -/
lemma RiemannRochEichler_regular_zero_of_zero_germs
    (hE : Module.finrank ℂ E = 1) (w : TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hw : HurwitzPrymRR_IsLinear w) (S : Set C)
    (ha : ∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0)
    (hz : ∀ p ∈ S, ∀ u, w ⟨p, u⟩ = 0)
    (hg : ∀ p, HurwitzPrymRR_loc hE w p =ᶠ[𝓝[≠] 0] 0) : w = 0 := by
  funext t
  by_cases ht : t.1 ∈ S
  · exact hz t.1 ht t.2
  have hloc : HurwitzPrymRR_loc hE w t.1 0 = 0 :=
    ((ha t.1 ht).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).mp (hg t.1) |>.self_of_nhds
  rw [RiemannRochEichler_loc_zero] at hloc
  have hv : t.2 = (b4cov_lineEquiv hE).symm t.2 • b4cov_lineEquiv hE 1 := by
    change (t.2 : E) = (b4cov_lineEquiv hE).symm t.2 • b4cov_lineEquiv hE 1
    rw [← map_smul, smul_eq_mul, mul_one]
    exact ((b4cov_lineEquiv hE).apply_symm_apply (t.2 : E)).symm
  have he := hw.smul t.1 ((b4cov_lineEquiv hE).symm t.2) (b4cov_lineEquiv hE 1)
  rw [hloc, mul_zero] at he
  exact (congrArg (fun u : E ↦ w ⟨t.1, u⟩) hv).trans he


/-- Differentials with fixed pole bounds and zero assigned pole values form a finite-dimensional space. -/
lemma RiemannRochEichler_exists_bounded_pole_space
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (S : Finset C) (N : ℕ) :
    ∃ W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ), Module.Finite ℂ W ∧
      ∀ w, w ∈ W ↔ b4c_IsMeroForm hE w ∧
        (∀ p, ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0) ∧
        (∀ p, p ∉ S → AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0) ∧
        ∀ p ∈ S, ∀ u, w ⟨p, u⟩ = 0 := by
  classical
  let W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ) :=
    { carrier := {w | b4c_IsMeroForm hE w ∧
        (∀ p, ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0) ∧
        (∀ p, p ∉ S → AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0) ∧
        ∀ p ∈ S, ∀ u, w ⟨p, u⟩ = 0}
      zero_mem' := by
        refine ⟨⟨?_, fun _ ↦ analyticAt_const.meromorphicAt⟩, ?_, fun _ _ ↦ analyticAt_const, ?_⟩
        · intro p c u v
          simp
        · intro p
          change _ ≤ meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) 0
          rw [meromorphicOrderAt_const, if_pos rfl]
          exact le_top
        · intro p hp u
          rfl
      add_mem' := by
        intro w v hw hv
        refine ⟨⟨?_, fun p ↦ (hw.1.2 p).add (hv.1.2 p)⟩, ?_, ?_, ?_⟩
        · intro p c u t
          change w ⟨p, c • u + t⟩ + v ⟨p, c • u + t⟩ = _
          rw [hw.1.1 p c u t, hv.1.1 p c u t]
          change _ = c * (w ⟨p, u⟩ + v ⟨p, u⟩) + (w ⟨p, t⟩ + v ⟨p, t⟩)
          ring
        · intro p
          change _ ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w p + HurwitzPrymRR_loc hE v p) 0
          exact (le_min (hw.2.1 p) (hv.2.1 p)).trans (meromorphicOrderAt_add (hw.1.2 p) (hv.1.2 p))
        · intro p hp
          exact (hw.2.2.1 p hp).add (hv.2.2.1 p hp)
        · intro p hp u
          change w ⟨p, u⟩ + v ⟨p, u⟩ = 0
          rw [hw.2.2.2 p hp u, hv.2.2.2 p hp u, add_zero]
      smul_mem' := by
        intro c w hw
        refine ⟨⟨?_, fun p ↦ (hw.1.2 p).const_smul c⟩, ?_, ?_, ?_⟩
        · intro p a u t
          change c * w ⟨p, a • u + t⟩ = a * (c * w ⟨p, u⟩) + c * w ⟨p, t⟩
          rw [hw.1.1 p a u t]
          ring
        · intro p
          change _ ≤ meromorphicOrderAt (c • HurwitzPrymRR_loc hE w p) 0
          by_cases hc : c = 0
          · rw [hc, zero_smul]
            change _ ≤ meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) 0
            rw [meromorphicOrderAt_const, if_pos rfl]
            exact le_top
          · rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc]
            exact hw.2.1 p
        · intro p hp
          exact (hw.2.2.1 p hp).const_smul
        · intro p hp u
          change c * w ⟨p, u⟩ = 0
          rw [hw.2.2.2 p hp u, mul_zero] }
  refine ⟨W, ?_, fun _ ↦ Iff.rfl⟩
  apply RiemannRochEichler_bounded_pole_family_finite hE W.subtype
    (fun v ↦ v.property.1) S N (fun v ↦ v.property.2.1)
    (fun v p hp ↦ (v.property.2.2.1 p hp).meromorphicOrderAt_nonneg)
  intro v hv
  apply Subtype.ext
  exact RiemannRochEichler_regular_zero_of_zero_germs hE v.1 v.property.1.1 (S : Set C)
    v.property.2.2.1 v.property.2.2.2 hv


/-- Every differential with prescribed finite pole bounds has a representative in one fixed finite-dimensional space. -/
lemma RiemannRochEichler_bounded_space_representatives
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (S : Finset C) (N : ℕ) :
    ∃ W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ), Module.Finite ℂ W ∧
      (∀ v ∈ W, b4c_IsMeroForm hE v ∧
        ∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE v p) 0) ∧
      ∀ w : b4c_MeroForm E C hE,
        (∀ p, ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0) →
        (∀ p ∉ S, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0) →
        ∃ v ∈ W, ∀ p, HurwitzPrymRR_loc hE v p =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE w p := by
  obtain ⟨W, hfin, hW⟩ := RiemannRochEichler_exists_bounded_pole_space hE S N
  refine ⟨W, hfin, ?_, ?_⟩
  · intro v hv
    have h := (hW v).mp hv
    exact ⟨h.1, h.2.2.1⟩
  · intro w ho hout
    obtain ⟨v, he, ha, _⟩ := RiemannRochEichler_regularize_off_poles hE w (S : Set C) hout
    let V : TangentBundle 𝓘(ℂ, E) C → ℂ := fun t ↦ if t.1 ∈ S then 0 else v t
    have hlin : HurwitzPrymRR_IsLinear V := by
      intro p c u t
      change (if p ∈ S then _ else _) = c * (if p ∈ S then _ else _) +
        (if p ∈ S then _ else _)
      by_cases hp : p ∈ S
      · simp only [if_pos hp, mul_zero, add_zero]
      · simp only [if_neg hp]
        exact v.property.1 p c u t
    have hev : ∀ p, HurwitzPrymRR_loc hE V p =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE v p :=
      RiemannRochEichler_loc_congr_off_finite hE (S : Set C) S.finite_toSet V v (by
        intro p hp u
        exact if_neg hp)
    have hew (p : C) := (hev p).trans (he p)
    refine ⟨V, (hW V).mpr ⟨⟨hlin, fun p ↦ (w.property.2 p).congr (hew p).symm⟩,
      ?_, ?_, ?_⟩, hew⟩
    · intro p
      rw [meromorphicOrderAt_congr (hew p)]
      exact ho p
    · intro p hp
      have hz : HurwitzPrymRR_loc hE V p 0 = HurwitzPrymRR_loc hE v p 0 := by
        rw [RiemannRochEichler_loc_zero, RiemannRochEichler_loc_zero]
        exact if_neg hp
      exact (ha p hp).congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hev p) hz).symm
    · intro p hp u
      exact if_pos hp


/-- Scalar meromorphic germs with fixed pole bounds embed, after multiplication by a differential, into one finite-dimensional space. -/
lemma RiemannRochEichler_scalar_bounded_space
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (S : Finset C) (N M : ℕ)
    (η : b4c_MeroForm E C hE)
    (hη : ∀ p, ((-(M : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE η p) 0)
    (hηout : ∀ p ∉ S, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE η p) 0) :
    ∃ W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ), Module.Finite ℂ W ∧
      (∀ v ∈ W, b4c_IsMeroForm hE v ∧
        ∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE v p) 0) ∧
      ∀ f : C → ℂ,
        let F := fun p z ↦ f ((extChartAt 𝓘(ℂ, E) p).symm
          (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))
        (∀ p, MeromorphicAt (F p) 0) →
        (∀ p, ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (F p) 0) →
        (∀ p ∉ S, 0 ≤ meromorphicOrderAt (F p) 0) →
        ∃ v ∈ W, ∀ p, HurwitzPrymRR_loc hE v p =ᶠ[𝓝[≠] 0]
          F p * HurwitzPrymRR_loc hE η p := by
  obtain ⟨W, hfin, hW, hrep⟩ := RiemannRochEichler_bounded_space_representatives hE S (N + M)
  refine ⟨W, hfin, hW, ?_⟩
  intro f
  dsimp only
  intro hm ho hout
  let w : TangentBundle 𝓘(ℂ, E) C → ℂ := fun t ↦ f t.1 * η t
  have hw : b4c_IsMeroForm hE w := by
    refine ⟨?_, fun p ↦ (hm p).mul (η.property.2 p)⟩
    intro p c u t
    change f p * η ⟨p, c • u + t⟩ = c * (f p * η ⟨p, u⟩) + f p * η ⟨p, t⟩
    rw [η.property.1 p c u t]
    ring
  have hloc (p : C) : HurwitzPrymRR_loc hE w p =
      (fun z ↦ f ((extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) *
      HurwitzPrymRR_loc hE η p := rfl
  have hwo (p : C) : ((-((N + M : ℕ) : ℤ)) : WithTop ℤ) ≤
      meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0 := by
    rw [hloc, meromorphicOrderAt_mul (hm p) (η.property.2 p)]
    have he : ((-((N + M : ℕ) : ℤ)) : WithTop ℤ) =
        ((-(N : ℤ)) : WithTop ℤ) + ((-(M : ℤ)) : WithTop ℤ) := by
      exact congrArg (fun z : ℤ ↦ (z : WithTop ℤ))
        (show -((N + M : ℕ) : ℤ) = -(N : ℤ) + -(M : ℤ) by push_cast; ring)
    rw [he]
    exact add_le_add (ho p) (hη p)
  have hwout (p : C) (hp : p ∉ S) : 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0 := by
    rw [hloc, meromorphicOrderAt_mul (hm p) (η.property.2 p)]
    exact add_nonneg (hout p hp) (hηout p hp)
  obtain ⟨v, hv, he⟩ := hrep ⟨w, hw⟩ hwo hwout
  exact ⟨v, hv, fun p ↦ (he p).trans (Filter.EventuallyEq.of_eq (hloc p))⟩


/-- A single bounded-pole function represents every parameter germ of a normalized coefficient. -/
lemma RiemannRochEichler_parameter_germ_representation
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
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0) :
    ∃ f : b4c_MeroFun E C,
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt
        (RiemannRochEichler_functionLocal hE f x) 0) ∧
      (∀ x, x ∉ Set.range a → x ≠ y → 0 ≤ meromorphicOrderAt
        (RiemannRochEichler_functionLocal hE f x) 0) ∧
      residue (RiemannRochEichler_functionLocal hE f y) 0 ≠ 0 ∧
      ∀ r, (fun t ↦ residue (fun z ↦ HurwitzPrymRR_loc hE
        (K ((extChartAt 𝓘(ℂ, E) r).symm
          (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) y z / z) 0)
        =ᶠ[𝓝[≠] 0] (fun t ↦
          (RiemannRochEichler_functionLocal hE f r t - (f q).elim 0 id) /
            residue (RiemannRochEichler_functionLocal hE f y) 0) := by
  obtain ⟨f, _, hfo, hfout, hres⟩ := RiemannRochEichler_function_with_extra_pole hE a ha b hb y hy
  let S := Set.range a ∪ ({q, y} : Set C)
  have hS : S.Finite := (Set.finite_range a).union (Set.toFinite _)
  have he : ∀ p ∉ S,
      residue (fun z ↦ HurwitzPrymRR_loc hE (K p) y z / z) 0 =
        ((f p).elim 0 id - (f q).elim 0 id) /
          residue (RiemannRochEichler_functionLocal hE f y) 0 := by
    intro p hp
    have hpA : p ∉ Set.range a := fun h ↦ hp (Or.inl h)
    have hpq : p ≠ q := fun h ↦ hp (Or.inr (Or.inl h))
    have hpy : p ≠ y := fun h ↦ hp (Or.inr (Or.inr h))
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hK p hpA hpq
    have hfp := (RiemannRochEichler_functionLocal_nonneg_iff hE f p).mp (hfout p hpA hpy)
    have hfq := (RiemannRochEichler_functionLocal_nonneg_iff hE f q).mp (hfout q hq (Ne.symm hyq))
    apply (eq_div_iff hres).mpr
    simpa only [mul_comm] using RiemannRochEichler_third_kind_reciprocity hE a p q y hpq
      (Ne.symm hpy) hyq f (K p) hfp hfq hfo hfout h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨f, hfo, hfout, hres, ?_⟩
  intro r
  exact RiemannRochEichler_scalar_loc_congr_off_finite hE S hS _ _ he r


/-- Parameter coefficient germs have only simple auxiliary and diagonal poles, with diagonal residue one. -/
lemma RiemannRochEichler_parameter_pole_data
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
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0) :
    let F := fun r t ↦ residue (fun z ↦ HurwitzPrymRR_loc hE
      (K ((extChartAt 𝓘(ℂ, E) r).symm
        (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) y z / z) 0
    (∀ r, MeromorphicAt (F r) 0) ∧
    (∀ r, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (F r) 0) ∧
    (∀ r, r ∉ Set.range a → r ≠ y → 0 ≤ meromorphicOrderAt (F r) 0) ∧
    residue (F y) 0 = 1 := by
  dsimp only
  obtain ⟨f, hfo, hfout, hr, he⟩ :=
    RiemannRochEichler_parameter_germ_representation hE a ha b hb q y hq hy hyq K hK
  let d := residue (RiemannRochEichler_functionLocal hE f y) 0
  let c := (f q).elim 0 id
  let H := fun r ↦ d⁻¹ • (RiemannRochEichler_functionLocal hE f r + fun _ ↦ -c)
  have hH (r : C) : H r = (fun t ↦
      (RiemannRochEichler_functionLocal hE f r t - c) / d) := by
    funext t
    simp only [H, Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_mul_inv, sub_eq_add_neg]
    exact mul_comm _ _
  have hm (r : C) : MeromorphicAt (H r) 0 :=
    ((RiemannRochEichler_fun_loc_meromorphic hE f r).add (MeromorphicAt.const _ _)).const_smul _
  have hbnd (r : C) (m : WithTop ℤ) (hm0 : m ≤ 0)
      (hmf : m ≤ meromorphicOrderAt (RiemannRochEichler_functionLocal hE f r) 0) :
      m ≤ meromorphicOrderAt (H r) 0 := by
    dsimp only [H]
    rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (inv_ne_zero hr)]
    exact (le_min hmf (hm0.trans (analyticAt_const.meromorphicOrderAt_nonneg))).trans
      (meromorphicOrderAt_add (RiemannRochEichler_fun_loc_meromorphic hE f r)
        (MeromorphicAt.const _ _))
  have heH (r : C) : (fun t ↦ residue (fun z ↦ HurwitzPrymRR_loc hE
      (K ((extChartAt 𝓘(ℂ, E) r).symm
        (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) y z / z) 0)
      =ᶠ[𝓝[≠] 0] H r := by
    rw [hH]
    exact he r
  refine ⟨fun r ↦ (hm r).congr (heH r).symm, ?_, ?_, ?_⟩
  · intro r
    rw [meromorphicOrderAt_congr (heH r)]
    exact hbnd r (-1) (by change ((-1 : ℤ) : WithTop ℤ) ≤ (0 : ℤ); exact WithTop.coe_le_coe.mpr (by omega)) (hfo r)
  · intro r hrA hry
    rw [meromorphicOrderAt_congr (heH r)]
    exact hbnd r 0 le_rfl (hfout r hrA hry)
  · rw [residue_congr_nhdsNE (heH y)]
    dsimp only [H]
    rw [residue_const_smul, residue_add (f := RiemannRochEichler_functionLocal hE f y) (g := fun _ ↦ -c)
      (RiemannRochEichler_fun_loc_meromorphic hE f y)
      (MeromorphicAt.const _ _), residue_eq_zero_of_analyticAt analyticAt_const, add_zero]
    change d⁻¹ * d = 1
    exact inv_mul_cancel₀ hr


/-- Multiplication by an analytic function vanishing at the pole has a removable germ with a derivative value. -/
lemma RiemannRochEichler_cancel_simple_pole {f g : ℂ → ℂ} {a : ℂ}
    (hf : MeromorphicAt f a) (ho : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f a)
    (hg : AnalyticAt ℂ g a) (hz : g a = 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧
      f * g =ᶠ[𝓝[≠] a] h ∧ h a = residue f a * deriv g a := by
  obtain ⟨k, hk, he⟩ := RiemannRochEichler_simple_pole_split hf ho
  have hd : AnalyticAt ℂ (dslope g a) a := by
    obtain ⟨P, hP⟩ := hg
    exact ⟨P.fslope, hP.has_fpower_series_dslope_fslope⟩
  refine ⟨fun z ↦ residue f a * dslope g a z + k z * g z,
    (analyticAt_const.mul hd).add (hk.mul hg), ?_, ?_⟩
  · filter_upwards [he, self_mem_nhdsWithin] with z hzf hza
    change f z * g z = _
    rw [hzf, dslope_of_ne g hza]
    simp only [slope, smul_eq_mul, vsub_eq_sub, hz, sub_zero, div_eq_mul_inv]
    ring
  · simp only [dslope_same, hz, mul_zero, add_zero]


/-- Multiplication by a difference of meromorphic values removes the moving pole with uniform remaining bounds. -/
lemma RiemannRochEichler_modified_parameter_orders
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
    (G : b4c_MeroFun E C) (hGy : G y ≠ OnePoint.infty) (N : ℕ)
    (hG : ∀ r, ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt
      (RiemannRochEichler_functionLocal hE G r) 0) :
    let H := fun r t ↦ (residue (fun z ↦ HurwitzPrymRR_loc hE
      (K ((extChartAt 𝓘(ℂ, E) r).symm
        (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) y z / z) 0) *
          (RiemannRochEichler_functionLocal hE G r t - (G y).elim 0 id)
    ∀ r, MeromorphicAt (H r) 0 ∧
      ((-((N : ℤ) + 1)) : WithTop ℤ) ≤ meromorphicOrderAt (H r) 0 ∧
      (r ∉ Set.range a → G r ≠ OnePoint.infty → 0 ≤ meromorphicOrderAt (H r) 0) := by
  dsimp only
  let F := fun r t ↦ residue (fun z ↦ HurwitzPrymRR_loc hE
    (K ((extChartAt 𝓘(ℂ, E) r).symm
      (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) y z / z) 0
  let B := fun r t ↦ RiemannRochEichler_functionLocal hE G r t - (G y).elim 0 id
  obtain ⟨hm, ho, hout, _⟩ :=
    RiemannRochEichler_parameter_pole_data hE a ha b hb q y hq hy hyq K hK
  have hB (r : C) : MeromorphicAt (B r) 0 :=
    (RiemannRochEichler_fun_loc_meromorphic hE G r).sub (MeromorphicAt.const _ _)
  have hBo (r : C) : ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (B r) 0 := by
    have hc : ((-(N : ℤ)) : WithTop ℤ) ≤ 0 :=
      WithTop.coe_le_coe.mpr (neg_nonpos.mpr (Int.natCast_nonneg N))
    have he : B r = RiemannRochEichler_functionLocal hE G r + fun _ ↦ -(G y).elim 0 id := by
      funext t
      exact sub_eq_add_neg _ _
    rw [he]
    exact (le_min (hG r) (hc.trans analyticAt_const.meromorphicOrderAt_nonneg)).trans
      (meromorphicOrderAt_add (RiemannRochEichler_fun_loc_meromorphic hE G r)
        (MeromorphicAt.const _ _))
  intro r
  change MeromorphicAt (F r * B r) 0 ∧ _ ≤ meromorphicOrderAt (F r * B r) 0 ∧ _
  refine ⟨(hm r).mul (hB r), ?_, ?_⟩
  · rw [meromorphicOrderAt_mul (hm r) (hB r)]
    have he : ((-((N : ℤ) + 1)) : WithTop ℤ) =
        (-1 : WithTop ℤ) + ((-(N : ℤ)) : WithTop ℤ) := by
      exact congrArg (fun z : ℤ ↦ (z : WithTop ℤ))
        (show -((N : ℤ) + 1) = (-1 : ℤ) + -(N : ℤ) by ring)
    rw [he]
    exact add_le_add (ho r) (hBo r)
  · intro hr hGr
    by_cases hry : r = y
    · subst r
      have haB : AnalyticAt ℂ (B y) 0 :=
        (RiemannRochEichler_functionLocal_analytic hE G y hGy).sub analyticAt_const
      have hzB : B y 0 = 0 := by
        simp [B, RiemannRochEichler_functionLocal, extChartAt_to_inv]
      obtain ⟨v, hv, he, _⟩ := RiemannRochEichler_cancel_simple_pole (hm y) (ho y) haB hzB
      change 0 ≤ meromorphicOrderAt (F y * B y) 0
      rw [meromorphicOrderAt_congr he]
      exact hv.meromorphicOrderAt_nonneg
    · change 0 ≤ meromorphicOrderAt (F r * B r) 0
      rw [meromorphicOrderAt_mul (hm r) (hB r)]
      exact add_nonneg (hout r hr hry)
        ((RiemannRochEichler_functionLocal_analytic hE G r hGr).sub
          analyticAt_const).meromorphicOrderAt_nonneg


end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
