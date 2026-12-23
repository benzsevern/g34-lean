module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part12Part1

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

/-- Evaluations are precisely the coordinates in a normalized holomorphic basis. -/
lemma RiemannRochEichler_normalized_coord (hE : Module.finrank ℂ E = 1)
    {ι : Type} (p : ι → C) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (p i) (b j) = if i = j then 1 else 0)
    (i : ι) : b.coord i = RiemannRochEichler_eval hE (p i) := by
  classical
  apply b.ext
  intro j
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    hb, eq_comm]


/-- Two distinct surface points have a global meromorphic function taking the finite values zero and one. -/
lemma RiemannRochEichler_function_separates_two_points
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (p q : C) (hpq : p ≠ q) :
    ∃ G : b4c_MeroFun E C, G p = (0 : ℂ) ∧ G q = (1 : ℂ) := by
  obtain ⟨f, _, hfp, hfo, _⟩ := RiemannRochEichler_function_with_single_pole hE p
  obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.mp (hfo q hpq.symm)
  let a := 1 - c
  let T := (Homeomorph.addRight a).onePointCongr
  have hT : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω T := RiemannRochTop_sphere_translation_holomorphic a
  have hTinf : T OnePoint.infty = OnePoint.infty := rfl
  have hTc : T (c : OnePoint ℂ) = (1 : ℂ) := by
    change ((c + a : ℂ) : OnePoint ℂ) = (1 : ℂ)
    dsimp [a]
    congr 1
    ring
  let G : b4c_MeroFun E C := ⟨b4cov_sphInv ∘ T ∘ f,
    RiemannRochTop_sphere_inversion_holomorphic.comp (hT.comp f.property.1), p, by
      change b4cov_sphInv (T (f p)) ≠ OnePoint.infty
      rw [hfp, hTinf, b4cov_sphInv_infty]
      exact OnePoint.coe_ne_infty 0⟩
  refine ⟨G, ?_, ?_⟩
  · change b4cov_sphInv (T (f p)) = (0 : ℂ)
    rw [hfp, hTinf, b4cov_sphInv_infty]
  · change b4cov_sphInv (T (f q)) = (1 : ℂ)
    rw [← hc, hTc, b4cov_sphInv_coe one_ne_zero, inv_one]


/-- Off-diagonal kernel data have a nonzero scalar difference and a regular parameter differential. -/
lemma RiemannRochEichler_off_diagonal_kernel_data
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (A : Set C) (hA : A.Finite)
    (p e : C) (hpe : p ≠ e) :
    ∃ (G : b4c_MeroFun E C) (η : b4c_MeroForm E C hE) (S : Finset C) (N M : ℕ),
      A ⊆ (S : Set C) ∧ G p = (0 : ℂ) ∧ G e = (1 : ℂ) ∧
      AnalyticAt ℂ (HurwitzPrymRR_loc hE η p) 0 ∧ HurwitzPrymRR_loc hE η p 0 ≠ 0 ∧
      (p ∉ A → p ∉ S) ∧
      (∀ r, ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt
        (RiemannRochEichler_functionLocal hE G r) 0) ∧
      (∀ r ∉ S, G r ≠ OnePoint.infty) ∧
      (∀ r, ((-(M : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE η r) 0) ∧
      ∀ r ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE η r) 0 := by
  classical
  obtain ⟨G, hGp, hGe⟩ := RiemannRochEichler_function_separates_two_points hE p e hpe
  have hnc : ∃ x y, G x ≠ G y := by
    refine ⟨p, e, ?_⟩
    rw [hGp, hGe]
    exact fun h ↦ zero_ne_one (OnePoint.coe_injective h)
  obtain ⟨P, N, hP, hGo⟩ := RiemannRochEichler_function_pole_bounds hE G hnc
  obtain ⟨η, hηa, hη0⟩ := RiemannRochEichler_local_unit_form hE p
  have hηo : meromorphicOrderAt (HurwitzPrymRR_loc hE η p) 0 = 0 := by
    rw [hηa.meromorphicOrderAt_eq, hηa.analyticOrderAt_eq_zero.mpr hη0]
    rfl
  obtain ⟨M, hMo⟩ := RiemannRochEichler_uniform_form_order hE η ⟨p, by rw [hηo]; exact WithTop.zero_ne_top⟩
  let B := {r : C | ¬ AnalyticAt ℂ (HurwitzPrymRR_loc hE η r) 0}
  have hB : B.Finite := RiemannRochEichler_nonanalytic_finite hE η
  let S := hA.toFinset ∪ P ∪ hB.toFinset
  refine ⟨G, η, S, N, M, ?_, hGp, hGe, hηa, hη0, ?_, hGo, ?_, hMo, ?_⟩
  · intro r hr
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (hA.mem_toFinset.mpr hr))
  · intro hp
    have hpP : p ∉ P := by
      intro h
      have hi := (hP p).mp h
      rw [hGp] at hi
      exact OnePoint.coe_ne_infty 0 hi
    simp only [S, Finset.mem_union, Set.Finite.mem_toFinset, not_or]
    exact ⟨⟨hp, hpP⟩, fun h ↦ h hηa⟩
  · intro r hr hGr
    apply hr
    exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hP r).mpr hGr))
  · intro r hr
    by_contra h
    apply hr
    exact Finset.mem_union_right _ (hB.mem_toFinset.mpr h)


/-- The extra-pole residue determines the auxiliary residues through the normalized holomorphic basis. -/
lemma RiemannRochEichler_extra_pole_residue_relation
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type}
    (a : ι → C) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (y : C) (hy : y ∉ Set.range a) (f : b4c_MeroFun E C)
    (ho : ∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt
      (RiemannRochEichler_functionLocal hE f x) 0)
    (hout : ∀ x, x ∉ Set.range a → x ≠ y → 0 ≤ meromorphicOrderAt
      (RiemannRochEichler_functionLocal hE f x) 0) (i : ι) :
    residue (RiemannRochEichler_functionLocal hE f (a i)) 0 =
      -(residue (RiemannRochEichler_functionLocal hE f y) 0 *
        RiemannRochEichler_eval hE y (b i)) := by
  classical
  let v : b4c_MeroForm E C hE := ⟨(b i).1, (b i).property.2,
    fun x ↦ (RiemannRochEichler_loc_analytic hE (b i) x).meromorphicAt⟩
  let w : b4c_MeroForm E C hE := ⟨fun t ↦ (f t.1).elim 0 id * v t,
    RiemannRochEichler_mul_meroForm hE f v⟩
  have hr (x : C) : b4c_res (hE := hE) w x =
      residue (RiemannRochEichler_functionLocal hE f x) 0 *
        RiemannRochEichler_eval hE x (b i) := by
    have hf : MeromorphicAt (RiemannRochEichler_functionLocal hE f x) 0 :=
      RiemannRochEichler_fun_loc_meromorphic hE f x
    have h := RiemannRochEichler_residue_mul_analytic hf (ho x)
      (RiemannRochEichler_loc_analytic hE (b i) x)
    change residue (RiemannRochEichler_functionLocal hE f x *
      HurwitzPrymRR_loc hE (b i).1 x) 0 = _
    rw [h]
    congr 1
    change (b i).1 ⟨(extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE 0), _⟩ = _
    rw [map_zero, add_zero, extChartAt_to_inv, b4cov_vec_self]
    rfl
  have hs : Function.support (b4c_res (hE := hE) w) ⊆ ({a i, y} : Finset C) := by
    intro x hx
    by_contra hn
    have hx' : x ≠ a i ∧ x ≠ y := by
      simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] using hn
    apply hx
    rw [hr]
    by_cases hxA : x ∈ Set.range a
    · obtain ⟨j, rfl⟩ := hxA
      have hji : j ≠ i := fun h ↦ hx'.1 (congrArg a h)
      rw [hb, if_neg hji, mul_zero]
    · rw [residue_eq_zero_of_meromorphicOrderAt_nonneg (hout x hxA hx'.2), zero_mul]
  have hai : a i ≠ y := fun h ↦ hy ⟨i, h⟩
  have hsum := b4c_residue_sum_aux hE w
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_insert (by simpa using hai),
    Finset.sum_singleton, hr, hr, hb, if_pos rfl, mul_one] at hsum
  exact eq_neg_of_add_eq_zero_left hsum


/-- The parameter residue at an auxiliary point is the negative normalized basis evaluation. -/
lemma RiemannRochEichler_parameter_auxiliary_residue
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
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0) (i : ι) :
    residue (fun t ↦ residue (fun z ↦ HurwitzPrymRR_loc hE
      (K ((extChartAt 𝓘(ℂ, E) (a i)).symm
        (extChartAt 𝓘(ℂ, E) (a i) (a i) + b4cov_lineEquiv hE t))) y z / z) 0) 0 =
      -RiemannRochEichler_eval hE y (b i) := by
  obtain ⟨f, hfo, hfout, hr, he⟩ :=
    RiemannRochEichler_parameter_germ_representation hE a ha b hb q y hq hy hyq K hK
  have hres := RiemannRochEichler_extra_pole_residue_relation hE a b hb y hy f hfo hfout i
  let d := residue (RiemannRochEichler_functionLocal hE f y) 0
  let c := (f q).elim 0 id
  rw [residue_congr_nhdsNE (he (a i))]
  have hfun : (fun t ↦ (RiemannRochEichler_functionLocal hE f (a i) t - c) / d) =
      d⁻¹ • (RiemannRochEichler_functionLocal hE f (a i) - fun _ ↦ c) := by
    funext t
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
    exact mul_comm _ _
  change residue (fun t ↦ (RiemannRochEichler_functionLocal hE f (a i) t - c) / d) 0 = _
  rw [hfun, residue_const_smul,
    residue_sub (f := RiemannRochEichler_functionLocal hE f (a i)) (g := fun _ ↦ c)
      (RiemannRochEichler_fun_loc_meromorphic hE f (a i)) (MeromorphicAt.const _ _),
    residue_eq_zero_of_analyticAt analyticAt_const, sub_zero, hres]
  change d⁻¹ * -(d * RiemannRochEichler_eval hE y (b i)) = _
  have hd : d ≠ 0 := hr
  field_simp


/-- Modified normalized parameter coefficients have the expected simple auxiliary residues. -/
lemma RiemannRochEichler_modified_auxiliary_residue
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
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0) (i : ι)
    (G : b4c_MeroFun E C) (hG : G (a i) ≠ OnePoint.infty)
    (η : b4c_MeroForm E C hE) (hη : AnalyticAt ℂ (HurwitzPrymRR_loc hE η (a i)) 0)
    (v : ℂ → ℂ)
    (hv : v =ᶠ[𝓝[≠] 0] (fun t ↦
      residue (fun z ↦ HurwitzPrymRR_loc hE
        (K ((extChartAt 𝓘(ℂ, E) (a i)).symm
          (extChartAt 𝓘(ℂ, E) (a i) (a i) + b4cov_lineEquiv hE t))) y z / z) 0 *
        (RiemannRochEichler_functionLocal hE G (a i) t - (G y).elim 0 id) *
          HurwitzPrymRR_loc hE η (a i) t)) :
    MeromorphicAt v 0 ∧ (-1 : WithTop ℤ) ≤ meromorphicOrderAt v 0 ∧
      residue v 0 = -RiemannRochEichler_eval hE y (b i) *
        ((G (a i)).elim 0 id - (G y).elim 0 id) * HurwitzPrymRR_loc hE η (a i) 0 := by
  let P := fun t ↦ residue (fun z ↦ HurwitzPrymRR_loc hE
    (K ((extChartAt 𝓘(ℂ, E) (a i)).symm
      (extChartAt 𝓘(ℂ, E) (a i) (a i) + b4cov_lineEquiv hE t))) y z / z) 0
  let U := fun t ↦ (RiemannRochEichler_functionLocal hE G (a i) t - (G y).elim 0 id) *
    HurwitzPrymRR_loc hE η (a i) t
  have hd := RiemannRochEichler_parameter_pole_data hE a ha b hb q y hq hy hyq K hK
  have hP : MeromorphicAt P 0 := hd.1 (a i)
  have hPo : (-1 : WithTop ℤ) ≤ meromorphicOrderAt P 0 := hd.2.1 (a i)
  have hU : AnalyticAt ℂ U 0 :=
    ((RiemannRochEichler_functionLocal_analytic hE G (a i) hG).sub analyticAt_const).mul hη
  have he : v =ᶠ[𝓝[≠] 0] P * U := by
    filter_upwards [hv] with t ht
    exact ht.trans (mul_assoc _ _ _)
  refine ⟨(hP.mul hU.meromorphicAt).congr he.symm, ?_, ?_⟩
  · rw [meromorphicOrderAt_congr he, meromorphicOrderAt_mul hP hU.meromorphicAt]
    simpa only [add_zero] using add_le_add hPo hU.meromorphicOrderAt_nonneg
  · rw [residue_congr_nhdsNE he, RiemannRochEichler_residue_mul_analytic hP hPo hU]
    have hr : residue P 0 = -RiemannRochEichler_eval hE y (b i) :=
      RiemannRochEichler_parameter_auxiliary_residue hE a ha b hb q y hq hy hyq K hK i
    rw [hr]
    simp only [U, RiemannRochEichler_functionLocal, map_zero, add_zero, extChartAt_to_inv,
      mul_assoc]


/-- Injective holomorphic maps have nonzero derivative in centred source and target coordinates. -/
lemma RiemannRochEichler_graph_coordinate_derivative
    (hE : Module.finrank ℂ E = 1) (f : C → C)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (hfi : Function.Injective f) (p : C) :
    deriv (b4cov_transport hE hE (b4cov_expr E E f p (f p))
      (extChartAt 𝓘(ℂ, E) p p)) 0 ≠ 0 := by
  let k := fun z ↦ (extChartAt 𝓘(ℂ, E) p).symm
    (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
  let j := fun z ↦ (extChartAt 𝓘(ℂ, E) (f p)).symm
    (extChartAt 𝓘(ℂ, E) (f p) (f p) + b4cov_lineEquiv hE z)
  let T := b4cov_transport hE hE (b4cov_expr E E f p (f p)) (extChartAt 𝓘(ℂ, E) p p)
  have hTa : AnalyticAt ℂ T 0 := by
    apply b4cov_transport_analyticAt
    apply b4cov_analyticAt_chart f hf p (f p) _ (mem_extChartAt_target p)
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source (f p)
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ), j (T z) = f (k z) :=
    RiemannRochEichler_graph_coordinates hE f hf p (f p) rfl
  have hlin : ContinuousAt (fun z : ℂ ↦ extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z) 0 :=
    continuous_const.continuousAt.add (b4cov_lineEquiv hE).continuous.continuousAt
  have ht : ∀ᶠ z : ℂ in 𝓝 0,
      extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z ∈ (extChartAt 𝓘(ℂ, E) p).target := by
    apply hlin.preimage_mem_nhds
    simpa only [map_zero, add_zero] using
      (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
  let U := {z : ℂ | j (T z) = f (k z) ∧
    extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z ∈ (extChartAt 𝓘(ℂ, E) p).target}
  have hU : U ∈ 𝓝 0 := hc.and ht
  have hi : Set.InjOn T U := by
    intro z hz w hw hzw
    have hkw : k z = k w := hfi (hz.1.symm.trans ((congrArg j hzw).trans hw.1))
    have he := congrArg (extChartAt 𝓘(ℂ, E) p) hkw
    change extChartAt 𝓘(ℂ, E) p ((extChartAt 𝓘(ℂ, E) p).symm _) =
      extChartAt 𝓘(ℂ, E) p ((extChartAt 𝓘(ℂ, E) p).symm _) at he
    rw [(extChartAt 𝓘(ℂ, E) p).right_inv hz.2,
      (extChartAt 𝓘(ℂ, E) p).right_inv hw.2] at he
    exact (b4cov_lineEquiv hE).injective (add_left_cancel he)
  obtain ⟨e, he0, he⟩ := RiemannRochTop_injective_analytic_local_homeomorph T 0 hTa U hU hi
  have hehol : AnalyticAt ℂ e 0 := by rw [he]; exact hTa
  have hd := RiemannRochTop_local_homeomorph_deriv_ne_zero e 0 he0 hehol
  rwa [he] at hd


/-- Scaling by the inverse transition derivative expresses fibre evaluations in a fixed chart. -/
lemma RiemannRochEichler_scaled_fibre_germ
    (hE : Module.finrank ℂ E = 1) (θ : TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hθ : HurwitzPrymRR_IsLinear θ) (e : C) :
    let k := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
      (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
    let d := fun t ↦ deriv (b4cov_transport hE hE
      (b4cov_expr E E (id : C → C) (k t) e) (extChartAt 𝓘(ℂ, E) (k t) (k t))) 0
    (fun t ↦ (d t)⁻¹ * θ ⟨k t, b4cov_lineEquiv hE 1⟩) =ᶠ[𝓝 0]
      HurwitzPrymRR_loc hE θ e := by
  let k := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
    (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
  let d := fun t ↦ deriv (b4cov_transport hE hE
    (b4cov_expr E E (id : C → C) (k t) e) (extChartAt 𝓘(ℂ, E) (k t) (k t))) 0
  have hlin : ContinuousAt (fun t : ℂ ↦ extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t) 0 :=
    continuous_const.continuousAt.add (b4cov_lineEquiv hE).continuous.continuousAt
  have ht : ∀ᶠ t : ℂ in 𝓝 0,
      extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t ∈ (extChartAt 𝓘(ℂ, E) e).target := by
    apply hlin.preimage_mem_nhds
    simpa only [map_zero, add_zero] using
      (isOpen_extChartAt_target e).mem_nhds (mem_extChartAt_target e)
  dsimp only
  filter_upwards [ht] with t ht
  have hks : k t ∈ (extChartAt 𝓘(ℂ, E) e).source :=
    (extChartAt 𝓘(ℂ, E) e).map_target ht
  have hcoord : (b4cov_lineEquiv hE).symm
      (extChartAt 𝓘(ℂ, E) e (k t) - extChartAt 𝓘(ℂ, E) e e) = t := by
    rw [(extChartAt 𝓘(ℂ, E) e).right_inv ht]
    simp only [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hd : d t ≠ 0 := (RiemannRochEichler_chart_transition_unit hE e (k t) hks).2
  have hc := RiemannRochEichler_chart_value hE θ hθ e (k t) hks
  dsimp only at hc
  rw [hcoord, RiemannRochEichler_loc_zero] at hc
  change (d t)⁻¹ * θ ⟨k t, b4cov_lineEquiv hE 1⟩ = HurwitzPrymRR_loc hE θ e t
  rw [hc]
  change (d t)⁻¹ * (HurwitzPrymRR_loc hE θ e t * d t) = _
  field_simp


/-- Scaled evaluation germs equal fixed-chart kernel coefficients times the scalar difference. -/
lemma RiemannRochEichler_chart_scaled_evaluation_germ [T1Space C]
    (hE : Module.finrank ℂ E = 1) (S : Set C) (hS : S.Finite)
    (K : C → b4c_MeroForm E C hE) (G : b4c_MeroFun E C) (β : C → ℂ)
    (F : C → TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hF : ∀ y ∉ S, ∀ r ∉ S, r ≠ y →
      F y ⟨r, b4cov_lineEquiv hE 1⟩ = HurwitzPrymRR_loc hE (K r) y 0 *
        ((G r).elim 0 id - (G y).elim 0 id) * β r)
    (e r : C) (hrS : r ∉ S) :
    let k := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
      (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
    let d := fun t ↦ deriv (b4cov_transport hE hE
      (b4cov_expr E E (id : C → C) (k t) e) (extChartAt 𝓘(ℂ, E) (k t) (k t))) 0
    (fun t ↦ (d t)⁻¹ * F (k t) ⟨r, b4cov_lineEquiv hE 1⟩) =ᶠ[𝓝[≠] 0]
      (fun t ↦ HurwitzPrymRR_loc hE (K r) e t *
        ((G r).elim 0 id - RiemannRochEichler_functionLocal hE G e t) * β r) := by
  let k := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
    (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
  let d := fun t ↦ deriv (b4cov_transport hE hE
    (b4cov_expr E E (id : C → C) (k t) e) (extChartAt 𝓘(ℂ, E) (k t) (k t))) 0
  have hlin : ContinuousAt (fun t : ℂ ↦ extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t) 0 :=
    continuous_const.continuousAt.add (b4cov_lineEquiv hE).continuous.continuousAt
  have ht : ∀ᶠ t : ℂ in 𝓝 0,
      extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t ∈ (extChartAt 𝓘(ℂ, E) e).target := by
    apply hlin.preimage_mem_nhds
    simpa only [map_zero, add_zero] using
      (isOpen_extChartAt_target e).mem_nhds (mem_extChartAt_target e)
  have havoid : ∀ᶠ y in 𝓝[≠] e, y ∉ S ∪ {r} := by
    have hs : ((S ∪ {r}) \ {e})ᶜ ∈ 𝓝 e :=
      (hS.union (Set.finite_singleton r)).sdiff.isClosed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with y hy hye
    exact fun h ↦ hy ⟨h, hye⟩
  have hav : ∀ᶠ t in 𝓝[≠] (0 : ℂ), k t ∉ S ∪ {r} :=
    RiemannRochEichler_inverse_coordinate_punctured hE e havoid
  dsimp only
  symm
  filter_upwards [nhdsWithin_le_nhds ht, hav] with t ht hav
  have hks : k t ∈ (extChartAt 𝓘(ℂ, E) e).source :=
    (extChartAt 𝓘(ℂ, E) e).map_target ht
  have hcoord : (b4cov_lineEquiv hE).symm
      (extChartAt 𝓘(ℂ, E) e (k t) - extChartAt 𝓘(ℂ, E) e e) = t := by
    rw [(extChartAt 𝓘(ℂ, E) e).right_inv ht]
    simp only [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hd : d t ≠ 0 := (RiemannRochEichler_chart_transition_unit hE e (k t) hks).2
  have hv := hF (k t) (fun h ↦ hav (Or.inl h)) r hrS (fun h ↦ hav (Or.inr h.symm))
  have hc := RiemannRochEichler_chart_value hE (K r) (K r).property.1 e (k t) hks
  dsimp only at hc
  rw [hcoord] at hc
  change HurwitzPrymRR_loc hE (K r) e t *
      ((G r).elim 0 id - (G (k t)).elim 0 id) * β r =
    (d t)⁻¹ * (F (k t)) ⟨r, b4cov_lineEquiv hE 1⟩
  rw [hv, hc]
  change _ = (d t)⁻¹ * (HurwitzPrymRR_loc hE (K r) e t * d t * _ * _)
  field_simp


/-- Analytic substitution preserves nonnegative meromorphic order, including locally constant substitutions. -/
lemma RiemannRochEichler_nonneg_order_comp
    {f g : ℂ → ℂ} {x : ℂ} (hf : MeromorphicAt f (g x)) (hg : AnalyticAt ℂ g x)
    (ho : 0 ≤ meromorphicOrderAt f (g x)) :
    0 ≤ meromorphicOrderAt (f ∘ g) x := by
  by_cases hc : EventuallyConst g (𝓝 x)
  · obtain ⟨c, hc⟩ := hc.eventuallyEq_const
    have he : (fun _ : ℂ ↦ f c) =ᶠ[𝓝 x] (f ∘ g) := by
      filter_upwards [hc] with z hz
      exact (congrArg f hz).symm
    exact (analyticAt_const.congr he).meromorphicOrderAt_nonneg
  · obtain ⟨u, hu, he⟩ := hf.meromorphicOrderAt_nonneg_iff.mp ho
    have hcomp : f ∘ g =ᶠ[𝓝[≠] x] u ∘ g := he.comp_tendsto (hg.map_nhdsNE hc)
    rw [meromorphicOrderAt_congr hcomp]
    exact (hu.comp hg).meromorphicOrderAt_nonneg


/-- A lower bound for local orders passes from generators to their linear span. -/
lemma RiemannRochEichler_order_bound_span
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (J : V →ₗ[ℂ] (ℂ → ℂ)) (S : Set V) (x : ℂ) (k : WithTop ℤ)
    (hS : ∀ v ∈ S, MeromorphicAt (J v) x ∧ k ≤ meromorphicOrderAt (J v) x) :
    ∀ v ∈ Submodule.span ℂ S,
      MeromorphicAt (J v) x ∧ k ≤ meromorphicOrderAt (J v) x := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv => exact hS v hv
  | zero =>
    rw [map_zero]
    refine ⟨MeromorphicAt.const _ _, ?_⟩
    change k ≤ meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) x
    rw [meromorphicOrderAt_const, if_pos rfl]
    exact le_top
  | add v w _ _ hv hw =>
    rw [map_add]
    exact ⟨hv.1.add hw.1, (le_min hv.2 hw.2).trans (meromorphicOrderAt_add hv.1 hw.1)⟩
  | smul c v _ hv =>
    rw [map_smul]
    refine ⟨hv.1.const_smul c, ?_⟩
    by_cases hc : c = 0
    · subst c
      simp only [zero_smul]
      change k ≤ meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) x
      rw [meromorphicOrderAt_const, if_pos rfl]
      exact le_top
    · rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc]
      exact hv.2


/-- Regular meromorphic parameter coordinates preserve a common lower bound on graph orders. -/
lemma RiemannRochEichler_graph_order_bound
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ev : X → Module.Dual ℂ V) (hsep : ∀ v, (∀ z, ev z v = 0) → v = 0)
    (J : V →ₗ[ℂ] (ℂ → ℂ)) (F : ℂ → V) (x : ℂ) (k : WithTop ℤ)
    (hF : ∀ z, MeromorphicAt (fun t ↦ ev z (F t)) x)
    (ho : ∀ z, 0 ≤ meromorphicOrderAt (fun t ↦ ev z (F t)) x)
    (hJ : ∀ v, MeromorphicAt (J v) x)
    (hJo : ∀ v, k ≤ meromorphicOrderAt (J v) x) :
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
      0 ≤ meromorphicOrderAt (P l) x := by
    intro l
    apply RiemannRochEichler_order_bound_span P (Set.range ev) x 0 _ l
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
    simpa only [zero_add] using add_le_add (hb (b.coord i)).2 (hJo (b i))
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


/-- Bounds on a family image control graph orders when the parameter coordinates have no poles. -/
lemma RiemannRochEichler_graph_order_bound_of_image
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ev : X → Module.Dual ℂ V) (hsep : ∀ v, (∀ z, ev z v = 0) → v = 0)
    (J : V →ₗ[ℂ] (ℂ → ℂ)) (F : ℂ → V) (x : ℂ) (k : WithTop ℤ)
    (hF : ∀ z, MeromorphicAt (fun t ↦ ev z (F t)) x)
    (hFo : ∀ z, 0 ≤ meromorphicOrderAt (fun t ↦ ev z (F t)) x)
    (hJ : ∀ t, MeromorphicAt (J (F t)) x)
    (ho : ∀ t, k ≤ meromorphicOrderAt (J (F t)) x) :
    k ≤ meromorphicOrderAt (fun z ↦ J (F z) z) x := by
  let W := Submodule.span ℂ (Set.range F)
  let F' : ℂ → W := fun t ↦ ⟨F t, Submodule.subset_span ⟨t, rfl⟩⟩
  let ev' : X → Module.Dual ℂ W := fun z ↦ (ev z).comp W.subtype
  have hsep' : ∀ v : W, (∀ z, ev' z v = 0) → v = 0 := by
    intro v hv
    apply Subtype.ext
    exact hsep v.1 hv
  have hb : ∀ v : W, MeromorphicAt (J v.1) x ∧
      k ≤ meromorphicOrderAt (J v.1) x := by
    intro v
    apply RiemannRochEichler_order_bound_span J (Set.range F) x k _ v.1 v.2
    rintro _ ⟨t, rfl⟩
    exact ⟨hJ t, ho t⟩
  exact RiemannRochEichler_graph_order_bound ev' hsep' (J.comp W.subtype) F' x k
    hF hFo (fun v ↦ (hb v).1) (fun v ↦ (hb v).2)


/-- A finite-dimensional family with regular meromorphic coordinates has an analytic germ representative. -/
lemma RiemannRochEichler_regularize_finite_family
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ev : X → Module.Dual ℂ V) (hsep : ∀ v, (∀ z, ev z v = 0) → v = 0)
    (F : ℂ → V) (x : ℂ)
    (hF : ∀ z, MeromorphicAt (fun t ↦ ev z (F t)) x)
    (ho : ∀ z, 0 ≤ meromorphicOrderAt (fun t ↦ ev z (F t)) x) :
    ∃ F' : ℂ → V, (∀ l : Module.Dual ℂ V, AnalyticAt ℂ (fun t ↦ l (F' t)) x) ∧
      F' =ᶠ[𝓝[≠] x] F := by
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
      0 ≤ meromorphicOrderAt (P l) x := by
    intro l
    apply RiemannRochEichler_order_bound_span P (Set.range ev) x 0 _ l
    · rw [hs]
      exact Submodule.mem_top
    · rintro _ ⟨z, rfl⟩
      exact ⟨hF z, ho z⟩
  let b := Module.finBasis ℂ V
  have hc (i : Fin (Module.finrank ℂ V)) : ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g x ∧ (fun t ↦ b.coord i (F t)) =ᶠ[𝓝[≠] x] g :=
    (hb (b.coord i)).1.meromorphicOrderAt_nonneg_iff.mp (hb (b.coord i)).2
  choose g hg he using hc
  let F' : ℂ → V := fun t ↦ ∑ i, g i t • b i
  refine ⟨F', ?_, ?_⟩
  · intro l
    have h : (fun t ↦ l (F' t)) = fun t ↦ ∑ i, g i t * l (b i) := by
      funext t
      simp only [F', map_sum, map_smul, smul_eq_mul]
    rw [h]
    exact Finset.analyticAt_fun_sum _ (fun i hi ↦ (hg i).mul analyticAt_const)
  · filter_upwards [Filter.eventually_all.mpr he] with t ht
    dsimp only [F']
    calc
      ∑ i, g i t • b i = ∑ i, b.coord i (F t) • b i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ht i]
      _ = F t := b.sum_repr (F t)


/-- A finite-dimensional simple-pole family has graph residue equal to its residue at the central parameter. -/
lemma RiemannRochEichler_finite_family_graph_residue
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ev : X → Module.Dual ℂ V) (hsep : ∀ v, (∀ z, ev z v = 0) → v = 0)
    (J : V →ₗ[ℂ] (ℂ → ℂ)) (F : ℂ → V) (x : ℂ)
    (hF : ∀ z, AnalyticAt ℂ (fun t ↦ ev z (F t)) x)
    (hJ : ∀ v, MeromorphicAt (J v) x)
    (ho : ∀ v, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (J v) x) :
    MeromorphicAt (fun z ↦ J (F z) z) x ∧
      residue (fun z ↦ J (F z) z) x = residue (J (F x)) x := by
  classical
  have hs : Submodule.span ℂ (Set.range ev) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    by_contra h
    push Not at h
    exact hv (hsep v (fun z ↦ h (ev z) ⟨z, rfl⟩))
  have hl (l : Module.Dual ℂ V) : AnalyticAt ℂ (fun t ↦ l (F t)) x := by
    have hm : l ∈ Submodule.span ℂ (Set.range ev) := by rw [hs]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem l hm =>
      obtain ⟨z, rfl⟩ := hm
      exact hF z
    | zero => exact analyticAt_const
    | add l m _ _ hl hm => exact hl.add hm
    | smul c l _ hl => exact hl.const_smul
  let b := Module.finBasis ℂ V
  let Q := fun i z ↦ b.coord i (F z) * J (b i) z
  have hQ (i : Fin (Module.finrank ℂ V)) : MeromorphicAt (Q i) x :=
    (hl (b.coord i)).meromorphicAt.mul (hJ (b i))
  have he : (fun z ↦ J (F z) z) = ∑ i, Q i := by
    funext z
    have h := congrArg (fun v : V ↦ J v z) (b.sum_repr (F z))
    simpa only [Q, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply] using h.symm
  have hrQ (i : Fin (Module.finrank ℂ V)) : residue (Q i) x =
      b.coord i (F x) * residue (J (b i)) x := by
    have h := RiemannRochEichler_residue_mul_analytic (hJ (b i)) (ho (b i)) (hl (b.coord i))
    change residue (fun z ↦ J (b i) z * b.coord i (F z)) x =
      residue (J (b i)) x * b.coord i (F x) at h
    simpa only [Q, mul_comm] using h
  refine ⟨he ▸ MeromorphicAt.sum (fun i hi ↦ hQ i), ?_⟩
  rw [he, residue_sum Finset.univ (fun i hi ↦ hQ i)]
  simp only [hrQ]
  let L := RiemannRochEichler_residueLinearMap J x hJ
  have h := congrArg L (b.sum_repr (F x))
  simpa only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply,
    L, RiemannRochEichler_residueLinearMap, LinearMap.coe_mk, AddHom.coe_mk] using h


/-- An analytic germ of parameter residues determines the residue on a graph with regular coordinates. -/
lemma RiemannRochEichler_graph_residue_from_germ
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ev : X → Module.Dual ℂ V) (hsep : ∀ v, (∀ z, ev z v = 0) → v = 0)
    (J : V →ₗ[ℂ] (ℂ → ℂ)) (F : ℂ → V) (x : ℂ)
    (hF : ∀ z, MeromorphicAt (fun t ↦ ev z (F t)) x)
    (hFo : ∀ z, 0 ≤ meromorphicOrderAt (fun t ↦ ev z (F t)) x)
    (hJ : ∀ v, MeromorphicAt (J v) x)
    (ho : ∀ v, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (J v) x)
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H x)
    (he : (fun t ↦ residue (J (F t)) x) =ᶠ[𝓝[≠] x] H) :
    residue (fun z ↦ J (F z) z) x = H x := by
  obtain ⟨F', ha, heF⟩ := RiemannRochEichler_regularize_finite_family ev hsep F x hF hFo
  have hg := (RiemannRochEichler_finite_family_graph_residue ev hsep J F' x
    (fun z ↦ ha (ev z)) hJ ho).2
  let L := RiemannRochEichler_residueLinearMap J x hJ
  have hL : (fun t ↦ L (F' t)) =ᶠ[𝓝[≠] x] H := by
    filter_upwards [heF, he] with t ht hr
    change residue (J (F' t)) x = H t
    rw [ht]
    exact hr
  have hv := ((ha L).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hH.continuousAt).mp hL |>.self_of_nhds
  have hegraph : (fun z ↦ J (F' z) z) =ᶠ[𝓝[≠] x] (fun z ↦ J (F z) z) :=
    heF.mono (fun z hz ↦ congrArg (fun v ↦ J v z) hz)
  rw [← residue_congr_nhdsNE hegraph, hg]
  exact hv


/-- Simple pole bounds on the family image suffice to extract graph residues from residue germs. -/
lemma RiemannRochEichler_graph_residue_from_image_germ
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ev : X → Module.Dual ℂ V) (hsep : ∀ v, (∀ z, ev z v = 0) → v = 0)
    (J : V →ₗ[ℂ] (ℂ → ℂ)) (F : ℂ → V) (x : ℂ)
    (hF : ∀ z, MeromorphicAt (fun t ↦ ev z (F t)) x)
    (hFo : ∀ z, 0 ≤ meromorphicOrderAt (fun t ↦ ev z (F t)) x)
    (hJ : ∀ t, MeromorphicAt (J (F t)) x)
    (ho : ∀ t, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (J (F t)) x)
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H x)
    (he : (fun t ↦ residue (J (F t)) x) =ᶠ[𝓝[≠] x] H) :
    residue (fun z ↦ J (F z) z) x = H x := by
  let W := Submodule.span ℂ (Set.range F)
  let F' : ℂ → W := fun t ↦ ⟨F t, Submodule.subset_span ⟨t, rfl⟩⟩
  let ev' : X → Module.Dual ℂ W := fun z ↦ (ev z).comp W.subtype
  have hsep' : ∀ v : W, (∀ z, ev' z v = 0) → v = 0 := by
    intro v hv
    apply Subtype.ext
    exact hsep v.1 hv
  have hb : ∀ v : W, MeromorphicAt (J v.1) x ∧
      (-1 : WithTop ℤ) ≤ meromorphicOrderAt (J v.1) x := by
    intro v
    apply RiemannRochEichler_order_bound_span J (Set.range F) x (-1) _ v.1 v.2
    rintro _ ⟨t, rfl⟩
    exact ⟨hJ t, ho t⟩
  exact RiemannRochEichler_graph_residue_from_germ ev' hsep' (J.comp W.subtype) F' x
    hF hFo (fun v ↦ (hb v).1) (fun v ↦ (hb v).2) H hH he


/-- Simple parameter poles and regular evaluation coordinates give modified graph residues. -/
lemma RiemannRochEichler_modified_graph_residue_from_germ [T1Space C]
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
    (e p : C) (himage : ∀ y, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F y).1 p) 0) (hG : G e ≠ OnePoint.infty)
    (hK : ∀ r ∉ S, r ≠ e → AnalyticAt ℂ (HurwitzPrymRR_loc hE (K r) e) 0)
    (T : ℂ → ℂ) (hT : AnalyticAt ℂ T 0) (hT0 : T 0 = 0)
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) :
    let j := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
      (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
    let d := fun t ↦ deriv (b4cov_transport hE hE
      (b4cov_expr E E (id : C → C) (j t) e) (extChartAt 𝓘(ℂ, E) (j t) (j t))) 0
    (fun z ↦ residue (HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p) 0)
      =ᶠ[𝓝[≠] 0] H →
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt
      (fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p z) 0 ∧
    residue (fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p z) 0 = H 0 := by
  dsimp only
  intro hres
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
  have hJ : ∀ z, MeromorphicAt (J (A z)) 0 :=
    fun z ↦ ((hw (F (j (T z)))).2 p).const_smul ((d (T z))⁻¹)
  have hJo : ∀ z, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (J (A z)) 0 := by
    intro z
    change (-1 : WithTop ℤ) ≤ meromorphicOrderAt
      ((d (T z))⁻¹ • HurwitzPrymRR_loc hE (F (j (T z))).1 p) 0
    by_cases hc : (d (T z))⁻¹ = 0
    · rw [hc, zero_smul]
      change (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) 0
      rw [meromorphicOrderAt_const, if_pos rfl]
      exact le_top
    · rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc]
      exact himage _
  exact ⟨RiemannRochEichler_graph_order_bound_of_image ev hsep J A 0 (-1)
    (fun r ↦ (hcoords r).1) (fun r ↦ (hcoords r).2) hJ hJo,
    RiemannRochEichler_graph_residue_from_image_germ ev hsep J A 0
      (fun r ↦ (hcoords r).1) (fun r ↦ (hcoords r).2) hJ hJo H hH hres⟩


/-- A regular separating denominator transfers modified graph residues to the graph differential. -/
lemma RiemannRochEichler_graph_residue_of_modified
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
    (p : C) (himage : ∀ y, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F y).1 p) 0)
    (hηa : AnalyticAt ℂ (HurwitzPrymRR_loc hE η p) 0)
    (hη0 : HurwitzPrymRR_loc hE η p 0 ≠ 0)
    (hGp : G p ≠ OnePoint.infty) (hGe : G (f p) ≠ OnePoint.infty)
    (hsep : (G p).elim 0 id ≠ (G (f p)).elim 0 id)
    (hK : ∀ r ∉ S, r ≠ f p → AnalyticAt ℂ (HurwitzPrymRR_loc hE (K r) (f p)) 0) :
    let T := b4cov_transport hE hE (b4cov_expr E E f p (f p)) (extChartAt 𝓘(ℂ, E) p p)
    let j := fun z ↦ (extChartAt 𝓘(ℂ, E) (f p)).symm
      (extChartAt 𝓘(ℂ, E) (f p) (f p) + b4cov_lineEquiv hE z)
    let d := fun t ↦ deriv (b4cov_transport hE hE
      (b4cov_expr E E (id : C → C) (j t) (f p)) (extChartAt 𝓘(ℂ, E) (j t) (j t))) 0
    ∀ H : ℂ → ℂ, AnalyticAt ℂ H 0 →
      (fun z ↦ residue (HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p) 0)
        =ᶠ[𝓝[≠] 0] H →
    residue (HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p) 0 = H 0 * deriv T 0 /
      (HurwitzPrymRR_loc hE η p 0 * ((G p).elim 0 id - (G (f p)).elim 0 id)) := by
  dsimp only
  intro H hH hres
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
  have hB := RiemannRochEichler_modified_graph_residue_from_germ hE S hS W hw ha hz
    K G (fun r ↦ η ⟨r, b4cov_lineEquiv hE 1⟩) F hF (f p) p himage hGe hK T hTa hT0 H hH hres
  have hNo : (-1 : WithTop ℤ) ≤ meromorphicOrderAt N 0 := by
    rw [show N = (fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p z) * deriv T from rfl,
      meromorphicOrderAt_mul
        (RiemannRochEichler_modified_graph_meromorphic hE S hS W hw ha hz K G
          (fun r ↦ η ⟨r, b4cov_lineEquiv hE 1⟩) F hF (f p) p T hTa hT0)
        hTa.deriv.meromorphicAt]
    simpa only [add_zero] using add_le_add hB.1 hTa.deriv.meromorphicOrderAt_nonneg
  have hNr : residue N 0 = H 0 * deriv T 0 := by
    change residue ((fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p z) * deriv T) 0 = _
    rw [RiemannRochEichler_residue_mul_analytic
      (RiemannRochEichler_modified_graph_meromorphic hE S hS W hw ha hz K G
        (fun r ↦ η ⟨r, b4cov_lineEquiv hE 1⟩) F hF (f p) p T hTa hT0) hB.1 hTa.deriv, hB.2]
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
    change H 0 * deriv T 0 * (D 0)⁻¹ = _
    dsimp only [D]
    rw [hk0]
    rfl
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


/-- The graph residue at an auxiliary point is the negative pulled-back normalized basis coefficient. -/
lemma RiemannRochEichler_normalized_graph_auxiliary_residue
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
    (i : ι) (hfp : f (a i) ≠ a i) (hfq : f (a i) ≠ q) :
    residue (HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) (a i)) 0 =
      -HurwitzPrymRR_loc hE (b i) (f (a i)) 0 *
        deriv (b4cov_transport hE hE (b4cov_expr E E f (a i) (f (a i)))
          (extChartAt 𝓘(ℂ, E) (a i) (a i))) 0 := by
  classical
  let p := a i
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
  let F' : C → W := fun y ↦ if y ∈ S then 0 else F y
  have hF' : ∀ y ∉ S, ∀ r ∉ S, r ≠ y →
      (F' y).1 ⟨r, b4cov_lineEquiv hE 1⟩ = HurwitzPrymRR_loc hE (K r) y 0 *
        ((G r).elim 0 id - (G y).elim 0 id) * η ⟨r, b4cov_lineEquiv hE 1⟩ := by
    intro y hy r hr hry
    simpa only [F', if_neg hy] using hF y hy r hr hry
  have hGpfin : G p ≠ OnePoint.infty := by rw [hGp]; exact OnePoint.coe_ne_infty _
  have haux (y : C) (hy : y ∉ S) :=
    RiemannRochEichler_modified_auxiliary_residue hE a ha b hb q y hq
      (hFA y hy) (hFq y hy) K hnorm i G hGpfin η hηa
      (HurwitzPrymRR_loc hE (F y).1 p) (hrep y hy p)
  have himage : ∀ y, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F' y).1 p) 0 := by
    intro y
    by_cases hy : y ∈ S
    · simp only [F', if_pos hy]
      change (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) 0
      rw [meromorphicOrderAt_const, if_pos rfl]
      exact le_top
    · simpa only [F', if_neg hy] using (haux y hy).2.1
  let T := b4cov_transport hE hE (b4cov_expr E E f p (f p)) (extChartAt 𝓘(ℂ, E) p p)
  let j := fun t ↦ (extChartAt 𝓘(ℂ, E) (f p)).symm
    (extChartAt 𝓘(ℂ, E) (f p) (f p) + b4cov_lineEquiv hE t)
  let d := fun t ↦ deriv (b4cov_transport hE hE
    (b4cov_expr E E (id : C → C) (j t) (f p)) (extChartAt 𝓘(ℂ, E) (j t) (j t))) 0
  have hTa : AnalyticAt ℂ T 0 := by
    apply b4cov_transport_analyticAt
    apply b4cov_analyticAt_chart f hf p (f p) _ (mem_extChartAt_target p)
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source (f p)
  have hT0 : T 0 = 0 := b4cov_transport_zero _ _ _ _
  have hd : deriv T 0 ≠ 0 := RiemannRochEichler_graph_coordinate_derivative hE f hf f.injective p
  have hnc : ¬ EventuallyConst T (𝓝 0) := by
    intro hc
    obtain ⟨c, hc⟩ := hc.eventuallyEq_const
    exact hd (hc.deriv_eq.trans (deriv_const _ _))
  have ht : Tendsto T (𝓝[≠] 0) (𝓝[≠] 0) := by
    have h := hTa.map_nhdsNE hnc
    rw [hT0] at h
    exact h
  have hGeFin : G (f p) ≠ OnePoint.infty := by rw [hGe]; exact OnePoint.coe_ne_infty _
  let H := fun z ↦ -HurwitzPrymRR_loc hE (b i) (f p) (T z) *
    ((G p).elim 0 id - RiemannRochEichler_functionLocal hE G (f p) (T z)) *
      HurwitzPrymRR_loc hE η p 0
  have hH : AnalyticAt ℂ H 0 :=
    (((hT0.symm ▸ RiemannRochEichler_loc_analytic hE (b i) (f p)).comp hTa).neg.mul
      (analyticAt_const.sub ((hT0.symm ▸ RiemannRochEichler_functionLocal_analytic
        hE G (f p) hGeFin).comp hTa))).mul analyticAt_const
  have hr : (fun z ↦ residue (HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F' (j (T z))).1) p) 0)
      =ᶠ[𝓝[≠] 0] H := by
    have hav := (RiemannRochEichler_coordinate_avoid_finite hE (S : Set C) S.finite_toSet (f p))
    have hsc := RiemannRochEichler_scaled_fibre_germ hE (b i).1 (b i).property.2 (f p)
    filter_upwards [ht hav, ht (nhdsWithin_le_nhds hsc)] with z hz hsc
    change j (T z) ∉ S at hz
    change (d (T z))⁻¹ * (b i).1 ⟨j (T z), b4cov_lineEquiv hE 1⟩ =
      HurwitzPrymRR_loc hE (b i) (f p) (T z) at hsc
    change residue ((d (T z))⁻¹ • HurwitzPrymRR_loc hE (F' (j (T z))).1 p) 0 = H z
    rw [residue_const_smul]
    simp only [F', if_neg hz]
    rw [(haux _ hz).2.2]
    change (d (T z))⁻¹ * (-(b i).1 ⟨j (T z), b4cov_lineEquiv hE 1⟩ *
      ((G p).elim 0 id - (G (j (T z))).elim 0 id) * HurwitzPrymRR_loc hE η p 0) = H z
    dsimp only [H, RiemannRochEichler_functionLocal]
    rw [← hsc]
    ring
  have hrgraph := RiemannRochEichler_graph_residue_of_modified hE (S : Set C) S.finite_toSet W
    (fun w ↦ (hW w.1 w.property).1) (fun w ↦ (hW w.1 w.property).2.1)
    (fun w ↦ (hW w.1 w.property).2.2) K G η F' hF' f hf f.injective p himage hηa hη0
    hGpfin hGeFin (by rw [hGp, hGe]; exact zero_ne_one)
    (fun r hr hre ↦ (hK r (hFA r hr) (hFq r hr)).2.2.2.1 (f p) hre.symm hfq) H hH hr
  rw [hrgraph]
  change H 0 * deriv T 0 / _ = _
  dsimp only [H]
  rw [hT0]
  have hGlocal0 : RiemannRochEichler_functionLocal hE G (f p) 0 = (G (f p)).elim 0 id := by
    simp only [RiemannRochEichler_functionLocal, map_zero, add_zero, extChartAt_to_inv]
  rw [hGlocal0, hGp, hGe]
  change (-HurwitzPrymRR_loc hE (b i) (f p) 0 * (0 - 1) * HurwitzPrymRR_loc hE η p 0) *
    deriv T 0 / (HurwitzPrymRR_loc hE η p 0 * (0 - 1)) =
    -HurwitzPrymRR_loc hE (b i) (f p) 0 * deriv T 0
  field_simp


end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
