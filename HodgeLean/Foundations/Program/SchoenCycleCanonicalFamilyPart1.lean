module

public import HodgeLean.Foundations.Program.SchoenCycleCanonicalDivisors
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import HodgeLean.Foundations.AnalyticDivisorAlgebraic4
public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceFinite

@[expose] public section

/-! # Local canonical differential families
Centred coefficients of actual holomorphic differentials vary analytically with their parameters.
-/

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open Manifold Filter Topology
open scoped BigOperators ContDiff
namespace HodgeLean.Foundations.Program

variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

/-- The actual centred coefficient of a linear family of holomorphic differentials. -/
def s2e_holomorphicCoefficientFamily
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C) (p : C)
    (az : (Fin n → ℂ) × ℂ) : ℂ :=
  ∑ i, az.1 i * HurwitzPrymRR_loc hE (b i) p az.2

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The parameter equation is the coefficient of the corresponding actual differential. -/
theorem s2e_holomorphicCoefficientFamily_eq_loc
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C) (p : C)
    (az : (Fin n → ℂ) × ℂ) :
    s2e_holomorphicCoefficientFamily hE b p az =
      HurwitzPrymRR_loc hE (∑ i, az.1 i • b i : b3_HolForm E C) p az.2 := by
  classical
  simp only [s2e_holomorphicCoefficientFamily, HurwitzPrymRR_loc, b4cov_coef,
    Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual coefficient equation is jointly analytic in parameters and the curve coordinate. -/
theorem s2e_holomorphicCoefficientFamily_analyticAt
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (p : C) (a : Fin n → ℂ) :
    AnalyticAt ℂ (s2e_holomorphicCoefficientFamily hE b p) (a, 0) := by
  classical
  apply Finset.analyticAt_fun_sum
  intro i hi
  have hcoef : AnalyticAt ℂ (fun az : (Fin n → ℂ) × ℂ => az.1 i) (a, 0) := by
    exact ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)).analyticAt (a, 0)
  have hloc : AnalyticAt ℂ (HurwitzPrymRR_loc hE (b i).val p) 0 :=
    RiemannRochEichler_loc_analytic hE (b i) p
  exact hcoef.mul (AnalyticAt.comp
    (f := fun az : (Fin n → ℂ) × ℂ => az.2)
    (g := HurwitzPrymRR_loc hE (b i).val p) hloc
    ((ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt (a, 0)))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The vertical derivative of the family is the derivative of its actual differential. -/
theorem s2e_holomorphicCoefficientFamily_vertical
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (p : C) (a : Fin n → ℂ) :
    fderiv ℂ (s2e_holomorphicCoefficientFamily hE b p) (a, 0) ∘L
        ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv (HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) p) 0) := by
  have hins : HasFDerivAt (fun z : ℂ => (a, z))
      (ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ) 0 :=
    (hasFDerivAt_const a 0).prodMk (hasFDerivAt_id 0)
  have hc := (s2e_holomorphicCoefficientFamily_analyticAt hE b p a).differentiableAt.hasFDerivAt.comp 0 hins
  have he : (fun z => s2e_holomorphicCoefficientFamily hE b p (a, z)) =
      HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) p := by
    funext z
    exact s2e_holomorphicCoefficientFamily_eq_loc hE b p (a, z)
  have hd := (RiemannRochEichler_loc_analytic hE (∑ i, a i • b i) p).differentiableAt.hasDerivAt
  have hc' : HasFDerivAt
      (HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) p)
      (fderiv ℂ (s2e_holomorphicCoefficientFamily hE b p) (a, 0) ∘L
        ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ) 0 := by
    simpa only [Function.comp_def, he] using hc
  exact hc'.unique hd.hasFDerivAt

/-- A simple zero makes the vertical derivative of the actual family invertible. -/
theorem s2e_holomorphicCoefficientFamily_vertical_isInvertible
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (p : C) (a : Fin n → ℂ)
    (hsimple : deriv (HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) p) 0 ≠ 0) :
    (fderiv ℂ (s2e_holomorphicCoefficientFamily hE b p) (a, 0) ∘L
      ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ).IsInvertible := by
  rw [s2e_holomorphicCoefficientFamily_vertical]
  let d := deriv (HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) p) 0
  have hd : d ≠ 0 := hsimple
  change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).IsInvertible
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d⁻¹)
  · ext
    simp [hd]
  · ext
    simp [hd]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A simple canonical zero has an analytic parameter branch with local uniqueness. -/
theorem s2e_holomorphicFamily_simple_zero_branch
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (p : C) (a : Fin n → ℂ)
    (hzero : HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) p 0 = 0)
    (hsimple : deriv (HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) p) 0 ≠ 0) :
    ∃ z : (Fin n → ℂ) → ℂ,
      AnalyticAt ℂ z a ∧ z a = 0 ∧
      (∀ᶠ a' in 𝓝 a,
        HurwitzPrymRR_loc hE (∑ i, a' i • b i : b3_HolForm E C) p (z a') = 0) ∧
      (∀ᶠ az : (Fin n → ℂ) × ℂ in 𝓝 (a, 0),
        HurwitzPrymRR_loc hE (∑ i, az.1 i • b i : b3_HolForm E C) p az.2 = 0 ↔
          z az.1 = az.2) := by
  let hc : ContDiffAt ℂ ω (s2e_holomorphicCoefficientFamily hE b p) (a, 0) :=
    (s2e_holomorphicCoefficientFamily_analyticAt hE b p a).contDiffAt
  let hi := s2e_holomorphicCoefficientFamily_vertical_isInvertible hE b p a hsimple
  let z := hc.implicitFunction (by simp) hi
  have hz : s2e_holomorphicCoefficientFamily hE b p (a, 0) = 0 :=
    (s2e_holomorphicCoefficientFamily_eq_loc hE b p (a, 0)).trans hzero
  refine ⟨z, (hc.contDiffAt_implicitFunction (by simp) hi).analyticAt,
    hc.implicitFunction_apply_self (by simp) hi, ?_, ?_⟩
  · simpa only [hz, s2e_holomorphicCoefficientFamily_eq_loc] using
      hc.eventually_apply_implicitFunction (by simp) hi
  · simpa only [hz, s2e_holomorphicCoefficientFamily_eq_loc] using
      hc.eventually_apply_eq_iff_implicitFunction (by simp) hi

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The implicit simple zero defines an actual holomorphic moving point of the curve. -/
theorem s2e_holomorphicFamily_simple_zero_point
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (p : C) (a : Fin n → ℂ)
    (hzero : HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) p 0 = 0)
    (hsimple : deriv (HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) p) 0 ≠ 0) :
    ∃ (z : (Fin n → ℂ) → ℂ) (x : (Fin n → ℂ) → C),
      AnalyticAt ℂ z a ∧ z a = 0 ∧
      ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ω x a ∧ x a = p ∧
      (∀ a', x a' = (extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE (z a'))) ∧
      (∀ᶠ a' in 𝓝 a,
        extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE (z a') ∈
          (extChartAt 𝓘(ℂ, E) p).target ∧
        HurwitzPrymRR_loc hE (∑ i, a' i • b i : b3_HolForm E C) p (z a') = 0) := by
  obtain ⟨z, hz, hza, heq, _⟩ :=
    s2e_holomorphicFamily_simple_zero_branch hE b p a hzero hsimple
  let A : (Fin n → ℂ) → E := fun a' =>
    extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE (z a')
  have hA : ContDiffAt ℂ ω A a :=
    contDiffAt_const.add ((b4cov_lineEquiv hE).contDiff.contDiffAt.comp a hz.contDiffAt)
  have hAa : A a = extChartAt 𝓘(ℂ, E) p p := by
    simp only [A, hza, map_zero, add_zero]
  have ht : A a ∈ (extChartAt 𝓘(ℂ, E) p).target := by
    rw [hAa]
    exact mem_extChartAt_target p
  have hi : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω
      (extChartAt 𝓘(ℂ, E) p).symm (A a) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds ht)
  refine ⟨z, (extChartAt 𝓘(ℂ, E) p).symm ∘ A, hz, hza,
    hi.comp a hA.contMDiffAt, ?_, fun _ => rfl, ?_⟩
  · change (extChartAt 𝓘(ℂ, E) p).symm (A a) = p
    rw [hAa]
    exact extChartAt_to_inv p
  · exact (hA.continuousAt.eventually
      ((isOpen_extChartAt_target p).mem_nhds ht)).and heq

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Vanishing of a chart coefficient means vanishing of the actual cotangent fibre. -/
theorem s2e_holomorphic_coefficient_zero_iff_fibre_zero
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (p : C) (z : ℂ)
    (ht : extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z ∈
      (extChartAt 𝓘(ℂ, E) p).target) :
    HurwitzPrymRR_loc hE θ p z = 0 ↔
      ∀ v : TangentSpace 𝓘(ℂ, E)
        ((extChartAt 𝓘(ℂ, E) p).symm
          (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)),
        θ.val ⟨_, v⟩ = 0 := by
  let q := (extChartAt 𝓘(ℂ, E) p).symm
    (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
  let L := b4cov_lineEquiv hE
  have hq : q ∈ (extChartAt 𝓘(ℂ, E) p).source :=
    (extChartAt 𝓘(ℂ, E) p).map_target ht
  change θ.val ⟨q, b4cov_vec p q (L 1)⟩ = 0 ↔ ∀ v : TangentSpace 𝓘(ℂ, E) q, θ.val ⟨q, v⟩ = 0
  constructor
  · intro hz v
    let c := L.symm (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p ⟨q, v⟩).2
    have hv : v = b4cov_vec p q (c • L 1) := by
      rw [← map_smul, smul_eq_mul, mul_one, ContinuousLinearEquiv.apply_symm_apply]
      exact (b4cov_vec_triv p q hq v).symm
    have h0 : θ.val ⟨q, 0⟩ = 0 := by
      have hh := θ.property.2 q 1 0 0
      simp only [one_smul, add_zero, one_mul] at hh
      linear_combination -hh
    rw [hv, b4cov_vec_smul p q hq]
    have hh := θ.property.2 q c (b4cov_vec p q (L 1)) 0
    simpa only [add_zero, hz, h0, mul_zero] using hh
  · intro h
    exact h _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Positive canonical divisor multiplicity is exactly vanishing of the cotangent fibre. -/
theorem s2e_holomorphic_divisor_pos_iff_fibre_zero
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (hθ : θ ≠ 0) (p : C) :
    0 < b4c_divForm (hE := hE) θ p ↔
      ∀ v : TangentSpace 𝓘(ℂ, E) p, θ.val ⟨p, v⟩ = 0 := by
  let w : b4c_MeroForm E C hE := ⟨θ, RiemannRochAna_hol_isMeroForm hE θ⟩
  have he := RiemannRochAna_coe_divForm_apply hE w
    (b4c_meroForm_orderSupport_finite_aux hE w) p
    (RiemannRochAna_hol_order_ne_top hE θ hθ p)
  have ha := RiemannRochEichler_loc_analytic hE θ p
  have hc : Tendsto (HurwitzPrymRR_loc hE θ p) (𝓝[≠] 0)
      (𝓝 (HurwitzPrymRR_loc hE θ p 0)) :=
    ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hz : HurwitzPrymRR_loc hE θ p 0 = 0 ↔
      ∀ v : TangentSpace 𝓘(ℂ, E) p, θ.val ⟨p, v⟩ = 0 := by
    have hh := s2e_holomorphic_coefficient_zero_iff_fibre_zero hE θ p 0
      (by simpa only [map_zero, add_zero] using mem_extChartAt_target p)
    have hpt : (extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE 0) = p := by
      rw [map_zero, add_zero]
      exact extChartAt_to_inv p
    rw [hpt] at hh
    exact hh
  rw [← hz]
  constructor
  · intro hp
    have ho : 0 < meromorphicOrderAt (HurwitzPrymRR_loc hE θ p) 0 := by
      rw [← he]
      exact_mod_cast hp
    exact tendsto_nhds_unique hc (tendsto_zero_of_meromorphicOrderAt_pos ho)
  · intro hp
    have ho := (tendsto_zero_iff_meromorphicOrderAt_pos ha.meromorphicAt).mp
      (by simpa only [hp] using hc)
    rw [← he] at ho
    exact_mod_cast ho

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A nonzero member of a finite holomorphic differential family stays nonzero nearby. -/
theorem s2e_holomorphicFamily_eventually_ne_zero
    {n : ℕ} (b : Fin n → b3_HolForm E C) (a : Fin n → ℂ)
    (ha : (∑ i, a i • b i : b3_HolForm E C) ≠ 0) :
    ∀ᶠ a' in 𝓝 a, (∑ i, a' i • b i : b3_HolForm E C) ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : TangentBundle 𝓘(ℂ, E) C,
      (∑ i, a i • b i : b3_HolForm E C).val v ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply ha
    exact Subtype.ext (funext hn)
  have hv' : (∑ i, a i * (b i).val v) ≠ 0 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using hv
  have hc : ContinuousAt (fun a' : Fin n → ℂ => ∑ i, a' i * (b i).val v) a :=
    (continuous_finsetSum Finset.univ
      (fun i _ => (continuous_apply i).mul continuous_const)).continuousAt
  filter_upwards [hc.eventually (isOpen_compl_singleton.mem_nhds hv')] with a' ha'
  intro hz
  apply ha'
  change (∑ i, a' i * (b i).val v) = 0
  have hh := congrArg (fun θ : b3_HolForm E C => θ.val v) hz
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] using hh

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A simple zero moves holomorphically inside the support of the actual canonical divisor. -/
theorem s2e_holomorphicFamily_simple_zero_divisor
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (p : C) (a : Fin n → ℂ)
    (hzero : HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) p 0 = 0)
    (hsimple : deriv (HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) p) 0 ≠ 0) :
    ∃ x : (Fin n → ℂ) → C,
      ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ω x a ∧ x a = p ∧
      (∀ᶠ a' in 𝓝 a,
        0 < b4c_divForm (hE := hE) (∑ i, a' i • b i : b3_HolForm E C) (x a')) := by
  obtain ⟨z, x, hz, hza, hx, hxa, hdef, heq⟩ :=
    s2e_holomorphicFamily_simple_zero_point hE b p a hzero hsimple
  have hn : (∑ i, a i • b i : b3_HolForm E C) ≠ 0 := by
    intro h
    apply hsimple
    rw [h]
    change deriv (0 : ℂ → ℂ) 0 = 0
    simp
  refine ⟨x, hx, hxa, ?_⟩
  filter_upwards [heq, s2e_holomorphicFamily_eventually_ne_zero b a hn] with a' ha' hn'
  apply (s2e_holomorphic_divisor_pos_iff_fibre_zero hE _ hn' (x a')).mpr
  have hh := (s2e_holomorphic_coefficient_zero_iff_fibre_zero hE
    (∑ i, a' i • b i : b3_HolForm E C) p (z a') ha'.1).mp ha'.2
  rw [← hdef a'] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Near a simple canonical divisor, holomorphic moving points enumerate the entire divisor. -/
theorem s2e_holomorphicFamily_simple_divisor_lift
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {n N : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ i, a i • b i : b3_HolForm E C) ≠ 0)
    (p : Fin N → C) (hp : Function.Injective p)
    (hzero : ∀ j, HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) (p j) 0 = 0)
    (hsimple : ∀ j, deriv (HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) (p j)) 0 ≠ 0)
    (hdegree : (N : ℤ) = 2 * (Module.finrank ℂ (b3_HolForm E C) : ℤ) - 2) :
    ∃ x : (Fin n → ℂ) → Fin N → C,
      (∀ j, ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ω (fun a' => x a' j) a) ∧
      x a = p ∧
      (∀ᶠ a' in 𝓝 a,
        (∑ i, a' i • b i : b3_HolForm E C) ≠ 0 ∧
        b4c_divForm (hE := hE) (∑ i, a' i • b i : b3_HolForm E C) =
          ∑ j, Finsupp.single (x a' j) (1 : ℤ)) := by
  classical
  choose x hx hxa hpos using fun j =>
    s2e_holomorphicFamily_simple_zero_divisor hE b (p j) a (hzero j) (hsimple j)
  have hpair (i j : Fin N) (hij : i ≠ j) :
      ∀ᶠ a' in 𝓝 a, x i a' ≠ x j a' := by
    have hc := (hx i).continuousAt.prodMk (hx j).continuousAt
    have hmem : (x i a, x j a) ∈ {q : C × C | q.1 ≠ q.2} := by
      simp only [Set.mem_setOf_eq, hxa]
      exact fun h => hij (hp h)
    exact hc.eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hmem)
  have hi := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_all.2 fun hij : i ≠ j => hpair i j hij
  refine ⟨fun a' j => x j a', hx, funext hxa, ?_⟩
  filter_upwards [eventually_all.2 hpos, hi,
    s2e_holomorphicFamily_eventually_ne_zero b a hne] with a' hpos' hi' hn'
  have hinj : Function.Injective (fun j => x j a') := by
    intro i j he
    by_contra hij
    exact hi' i j hij he
  refine ⟨hn', s2e_effectiveDivisor_eq_distinct_tuple _
    (s2e_holomorphic_divisor_effective hE _ hn')
    ((s2e_holomorphic_divisor_degree hE _ hn').trans hdegree.symm)
    _ hinj hpos'⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The analytic order in a centred chart is the actual canonical divisor multiplicity. -/
theorem s2e_holomorphic_divisor_analytic_order
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (hθ : θ ≠ 0) (p : C) :
    ∃ d : ℕ, analyticOrderAt (HurwitzPrymRR_loc hE θ p) 0 = d ∧
      (d : ℤ) = b4c_divForm (hE := hE) θ p := by
  have ha := RiemannRochEichler_loc_analytic hE θ p
  have hn : analyticOrderAt (HurwitzPrymRR_loc hE θ p) 0 ≠ ⊤ := by
    intro ht
    have hh := ha.meromorphicOrderAt_eq
    simp only [ht, ENat.map_top] at hh
    exact RiemannRochAna_hol_order_ne_top hE θ hθ p hh
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hn
  refine ⟨d, hd.symm, ?_⟩
  let w : b4c_MeroForm E C hE := ⟨θ, RiemannRochAna_hol_isMeroForm hE θ⟩
  have he := RiemannRochAna_coe_divForm_apply hE w
    (b4c_meroForm_orderSupport_finite_aux hE w) p
    (RiemannRochAna_hol_order_ne_top hE θ hθ p)
  change ((b4c_divForm (hE := hE) θ p : ℤ) : WithTop ℤ) =
    meromorphicOrderAt (HurwitzPrymRR_loc hE θ p) 0 at he
  rw [ha.meromorphicOrderAt_eq, ← hd, ENat.map_natCast] at he
  have hh : b4c_divForm (hE := hE) θ p = (d : ℤ) := by exact_mod_cast he
  exact hh.symm

/-- A holomorphic differential coefficient is analytic throughout its line chart. -/
theorem s2e_holomorphic_coefficient_analyticAt
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (p : C) (z : ℂ)
    (ht : extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z ∈
      (extChartAt 𝓘(ℂ, E) p).target) :
    AnalyticAt ℂ (HurwitzPrymRR_loc hE θ p) z := by
  have hf := b4cov_coef_analyticAt θ.val θ.property.1 p (b4cov_lineEquiv hE 1)
    (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z) ht
  have hg : AnalyticAt ℂ (fun w : ℂ =>
      extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w) z :=
    analyticAt_const.add ((b4cov_lineEquiv hE).toContinuousLinearMap.analyticAt z)
  exact AnalyticAt.comp (f := fun w : ℂ =>
    extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w)
    (g := b4cov_coef θ.val p (b4cov_lineEquiv hE 1)) hf hg

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Chart coefficient orders recover canonical multiplicities at every point of that chart. -/
theorem s2e_holomorphic_divisor_order_on_chart
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (hθ : θ ≠ 0)
    (p : C) (z : ℂ)
    (ht : extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z ∈
      (extChartAt 𝓘(ℂ, E) p).target) :
    ∃ d : ℕ, analyticOrderAt (HurwitzPrymRR_loc hE θ p) z = d ∧
      (d : ℤ) = b4c_divForm (hE := hE) θ
        ((extChartAt 𝓘(ℂ, E) p).symm
          (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)) := by
  let q := (extChartAt 𝓘(ℂ, E) p).symm
    (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
  have hq : q ∈ (extChartAt 𝓘(ℂ, E) p).source :=
    (extChartAt 𝓘(ℂ, E) p).map_target ht
  have hm := HurwitzPrymRR_ord_chart hE θ.val θ.property.2 p q hq
  have hcoord : (b4cov_lineEquiv hE).symm
      (extChartAt 𝓘(ℂ, E) p q - extChartAt 𝓘(ℂ, E) p p) = z := by
    rw [(extChartAt 𝓘(ℂ, E) p).right_inv ht, add_sub_cancel_left,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [hcoord] at hm
  have he : analyticOrderAt (HurwitzPrymRR_loc hE θ q) 0 =
      analyticOrderAt (HurwitzPrymRR_loc hE θ p) z := by
    apply WithTop.map_injective (f := fun m : ℕ => (m : ℤ)) (by intro i j h; change (i : ℤ) = (j : ℤ) at h; omega)
    change ENat.map (fun m : ℕ => (m : ℤ)) _ = ENat.map (fun m : ℕ => (m : ℤ)) _
    rw [← (RiemannRochEichler_loc_analytic hE θ q).meromorphicOrderAt_eq,
      ← (s2e_holomorphic_coefficient_analyticAt hE θ p z ht).meromorphicOrderAt_eq]
    exact hm
  obtain ⟨d, hd, hD⟩ := s2e_holomorphic_divisor_analytic_order hE θ hθ q
  exact ⟨d, he.symm.trans hd, hD⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Actual canonical multiplicities persist as zero counts in arbitrarily small chart discs. -/
theorem s2e_holomorphicFamily_local_zero_count
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ i, a i • b i : b3_HolForm E C) ≠ 0)
    (p : C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (r δ : ℝ), (d : ℤ) = b4c_divForm (hE := hE)
        (∑ i, a i • b i : b3_HolForm E C) p ∧
      0 < r ∧ r < ε ∧ 0 < δ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r,
        extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z ∈
          (extChartAt 𝓘(ℂ, E) p).target) ∧
      AnalyticOnNhd ℂ (s2e_holomorphicCoefficientFamily hE b p)
        (Metric.closedBall a δ ×ˢ Metric.closedBall (0 : ℂ) r) ∧
      (∀ a' ∈ Metric.closedBall a δ, ∀ z ∈ Metric.sphere (0 : ℂ) r,
        HurwitzPrymRR_loc hE (∑ i, a' i • b i : b3_HolForm E C) p z ≠ 0) ∧
      ∀ a' ∈ Metric.ball a δ,
        HodgeLean.Foundations.AnalyticDivisorAlgebraic4.zeroCount
          (HurwitzPrymRR_loc hE (∑ i, a' i • b i : b3_HolForm E C) p) 0 r = d := by
  obtain ⟨d, hd, hD⟩ := s2e_holomorphic_divisor_analytic_order hE _ hne p
  have haxis : (fun z => s2e_holomorphicCoefficientFamily hE b p (a, z)) =
      HurwitzPrymRR_loc hE (∑ i, a i • b i : b3_HolForm E C) p := by
    funext z
    exact s2e_holomorphicCoefficientFamily_eq_loc hE b p (a, z)
  have hline : ContinuousAt (fun z : ℂ =>
      extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z) 0 :=
    continuousAt_const.add (b4cov_lineEquiv hE).continuousAt
  have ht0 : extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE 0 ∈
      (extChartAt 𝓘(ℂ, E) p).target := by
    simpa only [map_zero, add_zero] using mem_extChartAt_target p
  obtain ⟨ρ, hρ, hρt⟩ := Metric.eventually_nhds_iff_ball.mp
    (hline.eventually ((isOpen_extChartAt_target p).mem_nhds ht0))
  have hord : analyticOrderAt
      (fun z => s2e_holomorphicCoefficientFamily hE b p (a, z)) 0 = d := by
    rw [haxis]
    exact hd
  obtain ⟨r, hr, hrε, δ, hδ, hf, hb, hc⟩ :=
    HodgeLean.Foundations.AnalyticDivisorAlgebraic4.spec_exists_zeroCount_eq_order
      (s2e_holomorphicCoefficientFamily_analyticAt hE b p a) hord (lt_min hε hρ)
  refine ⟨d, r, δ, hD, hr, hrε.trans_le (min_le_left _ _), hδ, ?_, hf, ?_, ?_⟩
  · intro z hz
    exact hρt z ((Metric.mem_closedBall.mp hz).trans_lt
      (hrε.trans_le (min_le_right _ _)))
  · intro a' ha' z hz
    simpa only [s2e_holomorphicCoefficientFamily_eq_loc] using hb a' ha' z hz
  · intro a' ha'
    simpa only [s2e_holomorphicCoefficientFamily_eq_loc] using hc a' ha'

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Weierstrass preparation of the actual differential family has its canonical multiplicity. -/
theorem s2e_holomorphicFamily_preparation
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ i, a i • b i : b3_HolForm E C) ≠ 0) (p : C) :
    ∃ d : ℕ, (d : ℤ) = b4c_divForm (hE := hE)
        (∑ i, a i • b i : b3_HolForm E C) p ∧
      ∃ u : (Fin n → ℂ) × ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
        ∃ c : Fin d → (Fin n → ℂ) → ℂ,
          (∀ j, AnalyticAt ℂ (c j) 0 ∧ c j 0 = 0) ∧
          (fun tz : (Fin n → ℂ) × ℂ => HurwitzPrymRR_loc hE
            (∑ i, (a + tz.1) i • b i : b3_HolForm E C) p tz.2) =ᶠ[𝓝 0]
            fun tz => u tz * HodgeLean.Foundations.AnalyticDivisorAlgebraic4.monicInLast c tz := by
  obtain ⟨d, hd, hD⟩ := s2e_holomorphic_divisor_analytic_order hE _ hne p
  have hs : AnalyticAt ℂ (fun tz : (Fin n → ℂ) × ℂ => (a + tz.1, tz.2)) 0 :=
    (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
  have hf' : AnalyticAt ℂ (fun tz : (Fin n → ℂ) × ℂ =>
      s2e_holomorphicCoefficientFamily hE b p (a + tz.1, tz.2)) 0 :=
    (s2e_holomorphicCoefficientFamily_analyticAt hE b p a).comp_of_eq hs (by simp)
  have hf : AnalyticAt ℂ (fun tz : (Fin n → ℂ) × ℂ => HurwitzPrymRR_loc hE
      (∑ i, (a + tz.1) i • b i : b3_HolForm E C) p tz.2) 0 := by
    simpa only [s2e_holomorphicCoefficientFamily_eq_loc] using hf'
  refine ⟨d, hD, ?_⟩
  exact HodgeLean.Foundations.AnalyticDivisorAlgebraic4.spec_weierstrass_preparation
    hf (by simpa only [add_zero] using hd)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Analytic local polynomials retain every actual canonical multiplicity, including repeated zeros. -/
theorem s2e_holomorphicFamily_local_polynomial
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ i, a i • b i : b3_HolForm E C) ≠ 0)
    (p : C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (r δ : ℝ) (c : Fin d → (Fin n → ℂ) → ℂ),
      (d : ℤ) = b4c_divForm (hE := hE) (∑ i, a i • b i : b3_HolForm E C) p ∧
      0 < r ∧ r < ε ∧ 0 < δ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r,
        extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z ∈
          (extChartAt 𝓘(ℂ, E) p).target) ∧
      (∀ j, AnalyticOnNhd ℂ (c j) (Metric.ball a δ)) ∧
      (∀ᶠ a' in 𝓝 a,
        (∑ i, a' i • b i : b3_HolForm E C) ≠ 0 ∧
        (∀ z, HodgeLean.Foundations.AnalyticDivisorAlgebraic4.monicInLast c (a', z) = 0 →
          z ∈ Metric.ball (0 : ℂ) r) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) r, ∃ e : ℕ,
          analyticOrderAt
            (fun w => HodgeLean.Foundations.AnalyticDivisorAlgebraic4.monicInLast c (a', w)) z = e ∧
          (e : ℤ) = b4c_divForm (hE := hE) (∑ i, a' i • b i : b3_HolForm E C)
            ((extChartAt 𝓘(ℂ, E) p).symm
              (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) := by
  obtain ⟨d, r, δ, hD, hr, hrε, hδ, ht, hf, hb, hcount⟩ :=
    s2e_holomorphicFamily_local_zero_count hE b a hne p hε
  have hbF : ∀ a' ∈ Metric.closedBall a δ, ∀ z ∈ Metric.sphere (0 : ℂ) r,
      s2e_holomorphicCoefficientFamily hE b p (a', z) ≠ 0 := by
    intro a' ha' z hz
    rw [s2e_holomorphicCoefficientFamily_eq_loc]
    exact hb a' ha' z hz
  have hc0 : HodgeLean.Foundations.AnalyticDivisorAlgebraic4.zeroCount
      (fun z => s2e_holomorphicCoefficientFamily hE b p (a, z)) 0 r = d := by
    simpa only [s2e_holomorphicCoefficientFamily_eq_loc] using
      hcount a (Metric.mem_ball_self hδ)
  obtain ⟨c, hc, hroots⟩ :=
    HodgeLean.Foundations.AnalyticDivisorAlgebraic4.spec_exists_monicInLast_orders hf hbF hc0
  refine ⟨d, r, δ, c, hD, hr, hrε, hδ, ht, hc, ?_⟩
  filter_upwards [Metric.ball_mem_nhds a hδ,
    s2e_holomorphicFamily_eventually_ne_zero b a hne] with a' ha' hn'
  obtain ⟨hroot, horder⟩ := hroots a' ha'
  refine ⟨hn', hroot, ?_⟩
  intro z hz
  obtain ⟨e, he, hdiv⟩ := s2e_holomorphic_divisor_order_on_chart hE _ hn' p z
    (ht z (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz).le))
  refine ⟨e, ?_, hdiv⟩
  have heq : analyticOrderAt
      (fun w => HodgeLean.Foundations.AnalyticDivisorAlgebraic4.monicInLast c (a', w)) z =
        analyticOrderAt (HurwitzPrymRR_loc hE (∑ i, a' i • b i : b3_HolForm E C) p) z := by
    simpa only [s2e_holomorphicCoefficientFamily_eq_loc] using horder z hz
  exact heq.trans he

/-- A monic complex polynomial has an exact tuple presentation with every root multiplicity. -/
theorem s2e_monic_polynomial_exists_root_tuple {d : ℕ}
    (q : Polynomial ℂ) (hq : q.Monic) (hd : q.natDegree = d) :
    ∃ z : Fin d → ℂ, q = ∏ i, (Polynomial.X - Polynomial.C (z i)) := by
  classical
  have hs := IsAlgClosed.splits q
  have hc : q.roots.card = d := hs.natDegree_eq_card_roots.symm.trans hd
  obtain ⟨z, hz⟩ := s2e_sym_exists_enumeration (⟨q.roots, hc⟩ : Sym ℂ d)
  change (List.ofFn z : Multiset ℂ) = q.roots at hz
  refine ⟨z, ?_⟩
  rw [hs.eq_prod_roots_of_monic hq, ← hz]
  simp only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
    Function.comp_def, List.prod_ofFn]

/-- Exact root-tuple presentations of a nonzero polynomial form a finite fibre. -/
theorem s2e_polynomial_root_tuples_finite {d : ℕ}
    (q : Polynomial ℂ) (hq : q ≠ 0) :
    Set.Finite {z : Fin d → ℂ | q = ∏ i, (Polynomial.X - Polynomial.C (z i))} := by
  classical
  have hf : (Set.univ.pi (fun _ : Fin d => {w : ℂ | q.IsRoot w})).Finite :=
    Set.Finite.pi fun _ => Polynomial.finite_setOfPred_isRoot hq
  apply hf.subset
  intro z hz i hi
  change q.eval (z i) = 0
  rw [hz]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (z i))

/-- Coefficients of a root-tuple polynomial are analytic even where roots coincide. -/
theorem s2e_rootTuple_coefficient_analyticAt {d : ℕ} (k : ℕ) (z₀ : Fin d → ℂ) :
    AnalyticAt ℂ (fun z : Fin d → ℂ =>
      (∏ i, (Polynomial.X - Polynomial.C (z i))).coeff k) z₀ := by
  classical
  have hfactor (i : Fin d) (j : ℕ) : AnalyticAt ℂ
      (fun z : Fin d → ℂ => (Polynomial.X - Polynomial.C (z i)).coeff j) z₀ := by
    by_cases hj0 : j = 0
    · subst j
      have he : (fun z : Fin d → ℂ =>
          (Polynomial.X - Polynomial.C (z i)).coeff 0) = fun z => -z i := by
        funext z
        simp
      rw [he]
      exact ((ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt z₀).neg
    · by_cases hj1 : j = 1
      · subst j
        simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : Fin d → ℂ => (1 : ℂ)) z₀)
      · have he : (fun z : Fin d → ℂ =>
            (Polynomial.X - Polynomial.C (z i)).coeff j) = fun _ => 0 := by
          funext z
          simp [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, hj0, Ne.symm hj1]
        rw [he]
        exact analyticAt_const
  have hprod (s : Finset (Fin d)) : ∀ j, AnalyticAt ℂ
      (fun z : Fin d → ℂ => (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i))).coeff j) z₀ := by
    induction s using Finset.induction_on with
    | empty =>
      intro j
      simp only [Finset.prod_empty]
      exact analyticAt_const
    | @insert i s hi ih =>
      intro j
      simp only [Finset.prod_insert hi, Polynomial.coeff_mul]
      apply Finset.analyticAt_fun_sum
      intro kl hkl
      exact (hfactor i kl.1).mul (ih kl.2)
  exact hprod Finset.univ k

/-- Root-tuple coefficient equations vary analytically in parameters and roots together. -/
theorem s2e_rootTuple_coefficient_equation_analyticAt {n d : ℕ}
    {c : (Fin n → ℂ) → ℂ} {a : Fin n → ℂ} (hc : AnalyticAt ℂ c a)
    (k : ℕ) (z : Fin d → ℂ) :
    AnalyticAt ℂ (fun az : (Fin n → ℂ) × (Fin d → ℂ) =>
      (∏ i, (Polynomial.X - Polynomial.C (az.2 i))).coeff k - c az.1) (a, z) := by
  have hl : AnalyticAt ℂ (fun az : (Fin n → ℂ) × (Fin d → ℂ) =>
      (∏ i, (Polynomial.X - Polynomial.C (az.2 i))).coeff k) (a, z) :=
    (s2e_rootTuple_coefficient_analyticAt k z).comp_of_eq
      ((ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin d → ℂ)).analyticAt (a, z)) rfl
  have hr : AnalyticAt ℂ (fun az : (Fin n → ℂ) × (Fin d → ℂ) => c az.1) (a, z) :=
    hc.comp_of_eq
      ((ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin d → ℂ)).analyticAt (a, z)) rfl
  exact hl.sub hr

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Exact root-tuple incidence is locally analytic and has finite fibres over nonzero polynomials. -/
theorem s2e_rootTuple_incidence_analytic_finite {n d : ℕ}
    (q : (Fin n → ℂ) → Polynomial ℂ) (a : Fin n → ℂ)
    (hdegree : ∀ a', (q a').natDegree ≤ d)
    (hq : ∀ k, AnalyticAt ℂ (fun a' => (q a').coeff k) a)
    (z : Fin d → ℂ) :
    HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
      {az : (Fin n → ℂ) × (Fin d → ℂ) |
        q az.1 = ∏ i, (Polynomial.X - Polynomial.C (az.2 i))} (a, z) ∧
      ∀ a', q a' ≠ 0 →
        Set.Finite {z' : Fin d → ℂ | q a' = ∏ i, (Polynomial.X - Polynomial.C (z' i))} := by
  classical
  let g (j : Fin (d + 1)) (az : (Fin n → ℂ) × (Fin d → ℂ)) : ℂ :=
    (∏ i, (Polynomial.X - Polynomial.C (az.2 i))).coeff j.val - (q az.1).coeff j.val
  have hg (j : Fin (d + 1)) : AnalyticAt ℂ (g j) (a, z) :=
    s2e_rootTuple_coefficient_equation_analyticAt (hq j.val) j.val z
  have hevent : ∀ᶠ az in 𝓝 (a, z), ∀ j : Fin (d + 1), AnalyticAt ℂ (g j) az :=
    eventually_all.2 fun j => (hg j).eventually_analyticAt
  obtain ⟨V, hVS, hV, haV⟩ := eventually_nhds_iff.mp hevent
  refine ⟨⟨V, hV, haV, Fin (d + 1), inferInstance, g,
    fun j y hy => hVS y hy j, ?_⟩, fun a' ha' => s2e_polynomial_root_tuples_finite (q a') ha'⟩
  intro az haz
  have hprod : (∏ i : Fin d, (Polynomial.X - Polynomial.C (az.2 i))).natDegree ≤ d := by
    calc
      _ ≤ ∑ i : Fin d, (Polynomial.X - Polynomial.C (az.2 i)).natDegree :=
        Polynomial.natDegree_prod_le Finset.univ (fun i => Polynomial.X - Polynomial.C (az.2 i))
      _ = d := by simp
  change q az.1 = (∏ i, (Polynomial.X - Polynomial.C (az.2 i))) ↔ ∀ j, g j az = 0
  rw [Polynomial.ext_iff_natDegree_le (hdegree az.1) hprod]
  constructor
  · intro h j
    exact sub_eq_zero.mpr (h j.val (by omega)).symm
  · intro h k hk
    exact (sub_eq_zero.mp (h ⟨k, by omega⟩)).symm

open HodgeLean.Foundations.AnalyticDivisorAlgebraic5

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- An analytic monic family has a locally analytic root-tuple cover with nonempty finite fibres. -/
theorem s2e_monic_rootTuple_analytic_cover {n d : ℕ}
    (c : Fin d → (Fin n → ℂ) → ℂ) (a : Fin n → ℂ)
    (hc : ∀ j, AnalyticAt ℂ (c j) a) :
    (∀ z : Fin d → ℂ, HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
      {az : (Fin n → ℂ) × (Fin d → ℂ) |
        monicPoly c az.1 = ∏ i, (Polynomial.X - Polynomial.C (az.2 i))} (a, z)) ∧
      ∀ a', Set.Finite {z : Fin d → ℂ |
        monicPoly c a' = ∏ i, (Polynomial.X - Polynomial.C (z i))} ∧
        ∃ z : Fin d → ℂ, monicPoly c a' = ∏ i, (Polynomial.X - Polynomial.C (z i)) := by
  have hm (a' : Fin n → ℂ) := spec_monicPoly_aux c a'
  have hd (a' : Fin n → ℂ) : (monicPoly c a').natDegree ≤ d := by
    have hh := (hm a').2.1
    omega
  refine ⟨fun z => (s2e_rootTuple_incidence_analytic_finite (monicPoly c) a hd
    (gaga5b_analyticAt_coeff_monicPoly hc) z).1, ?_⟩
  intro a'
  exact ⟨s2e_polynomial_root_tuples_finite _ (hm a').1.ne_zero,
    s2e_monic_polynomial_exists_root_tuple _ (hm a').1 (hm a').2.1⟩

/-- Every exact root tuple of a nonzero polynomial is isolated, including repeated roots. -/
theorem s2e_polynomial_root_tuple_isolated {d : ℕ} (q : Polynomial ℂ) (hq : q ≠ 0)
    (z : Fin d → ℂ) (hz : q = ∏ i, (Polynomial.X - Polynomial.C (z i))) :
    ∃ r > 0, ∀ w : Fin d → ℂ, dist w z < r →
      q = ∏ i, (Polynomial.X - Polynomial.C (w i)) → w = z := by
  have hf := s2e_polynomial_root_tuples_finite q hq (d := d)
  obtain ⟨r, hr, he⟩ := Metric.exists_ball_inter_eq_singleton_of_mem_discrete hf.isDiscrete hz
  refine ⟨r, hr, fun w hw hq' => ?_⟩
  have hm : w ∈ Metric.ball z r ∩ {w : Fin d → ℂ |
      q = ∏ i, (Polynomial.X - Polynomial.C (w i))} := ⟨hw, hq'⟩
  rw [he] at hm
  exact hm

/-- Appending analytic evaluation coordinates to root incidence gives a locally analytic graph. -/
theorem s2e_rootTuple_graph_analytic {n d b : ℕ}
    (q : (Fin n → ℂ) → Polynomial ℂ) (a : Fin n → ℂ)
    (hdegree : ∀ a', (q a').natDegree ≤ d)
    (hq : ∀ k, AnalyticAt ℂ (fun a' => (q a').coeff k) a)
    (F : (Fin d → ℂ) → (Fin b → ℂ)) (z : Fin d → ℂ)
    (hF : AnalyticAt ℂ F z) (y : Fin b → ℂ) :
    HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
      {p : ((Fin n → ℂ) × (Fin b → ℂ)) × (Fin d → ℂ) |
        q p.1.1 = ∏ i, (Polynomial.X - Polynomial.C (p.2 i)) ∧ F p.2 = p.1.2}
      ((a, y), z) := by
  let φ := fun p : ((Fin n → ℂ) × (Fin b → ℂ)) × (Fin d → ℂ) => (p.1.1, p.2)
  have hφ : ∀ p, AnalyticAt ℂ φ p := fun p => (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have hi := (s2e_rootTuple_incidence_analytic_finite q a hdegree hq z).1.preimage hφ
    (y₀ := ((a, y), z))
  obtain ⟨V, hVo, hVp, κ, hκ, g, hg, he⟩ := hi
  letI : Finite κ := hκ
  let G := fun j : Fin b => fun p : ((Fin n → ℂ) × (Fin b → ℂ)) × (Fin d → ℂ) =>
    F p.2 j - p.1.2 j
  have hG : ∀ j, AnalyticAt ℂ (G j) ((a, y), z) := by
    intro j
    have hl : AnalyticAt ℂ (fun p : ((Fin n → ℂ) × (Fin b → ℂ)) × (Fin d → ℂ) =>
        F p.2 j) ((a, y), z) :=
      (analyticAt_pi_iff.mp hF j).comp_of_eq analyticAt_snd rfl
    have hm : AnalyticAt ℂ (fun p : ((Fin n → ℂ) × (Fin b → ℂ)) × (Fin d → ℂ) =>
        p.1.2) ((a, y), z) := analyticAt_snd.comp analyticAt_fst
    have hr : AnalyticAt ℂ (fun p : ((Fin n → ℂ) × (Fin b → ℂ)) × (Fin d → ℂ) =>
        p.1.2 j) ((a, y), z) :=
      ((ContinuousLinearMap.proj j : (Fin b → ℂ) →L[ℂ] ℂ).analyticAt y).comp_of_eq hm rfl
    exact hl.sub hr
  have hall : ∀ᶠ p in nhds ((a, y), z), ∀ j, AnalyticAt ℂ (G j) p :=
    eventually_all.2 fun j => (hG j).eventually_analyticAt
  obtain ⟨W, hWsub, hWo, hWp⟩ := eventually_nhds_iff.mp hall
  refine ⟨V ∩ W, hVo.inter hWo, ⟨hVp, hWp⟩, κ ⊕ Fin b, inferInstance,
    Sum.elim g G, ?_, ?_⟩
  · intro j p hp
    cases j with
    | inl j => exact hg j p hp.1
    | inr j => exact hWsub p hp.2 j
  · intro p hp
    have hh := he p hp.1
    change (q p.1.1 = ∏ i, (Polynomial.X - Polynomial.C (p.2 i))) ↔ _ at hh
    constructor
    · rintro ⟨hq', hF'⟩ j
      cases j with
      | inl j => exact hh.mp hq' j
      | inr j => exact sub_eq_zero.mpr (congrFun hF' j)
    · intro h
      refine ⟨hh.mpr (fun j => h (Sum.inl j)), ?_⟩
      funext j
      exact sub_eq_zero.mp (h (Sum.inr j))

/-- Eliminating isolated root tuples gives a local analytic evaluation image through collisions. -/
theorem s2e_rootTuple_evaluation_image_analytic {n d b : ℕ}
    (q : (Fin n → ℂ) → Polynomial ℂ) (a : Fin n → ℂ)
    (hdegree : ∀ a', (q a').natDegree ≤ d)
    (hq : ∀ k, AnalyticAt ℂ (fun a' => (q a').coeff k) a)
    (hqa : q a ≠ 0) (F : (Fin d → ℂ) → (Fin b → ℂ))
    (z : Fin d → ℂ) (hz : q a = ∏ i, (Polynomial.X - Polynomial.C (z i)))
    (hF : AnalyticAt ℂ F z) :
    ∃ ρ > 0, ∀ ε, 0 < ε → ε ≤ ρ →
      HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
        {ay : (Fin n → ℂ) × (Fin b → ℂ) | ∃ w : Fin d → ℂ,
          dist w z < ε ∧
          q ay.1 = ∏ i, (Polynomial.X - Polynomial.C (w i)) ∧ F w = ay.2}
        (a, F z) := by
  have hg := s2e_rootTuple_graph_analytic q a hdegree hq F z hF (F z)
  obtain ⟨r, hr, hiso⟩ := s2e_polynomial_root_tuple_isolated (q a) hqa z hz
  exact HodgeLean.Foundations.Analytic.anf_eliminate d hg
    ⟨r, hr, fun w hw h => hiso w hw h.1⟩

/-- Symmetric evaluation is constant on exact root presentations, with repeated roots retained. -/
theorem s2e_rootTuple_symmetric_evaluation_eq {d : ℕ} {T : Type*}
    (F : (Fin d → ℂ) → T)
    (hF : ∀ (w : Fin d → ℂ) (σ : Equiv.Perm (Fin d)), F (fun i => w (σ i)) = F w)
    (z w : Fin d → ℂ)
    (h : (∏ i, (Polynomial.X - Polynomial.C (z i))) =
      ∏ i, (Polynomial.X - Polynomial.C (w i))) : F z = F w := by
  have hr (v : Fin d → ℂ) :
      (∏ i, (Polynomial.X - Polynomial.C (v i))).roots = (List.ofFn v : Multiset ℂ) := by
    simpa only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
      Function.comp_def, List.prod_ofFn] using
      Polynomial.roots_multiset_prod_X_sub_C (List.ofFn v : Multiset ℂ)
  have hm : (List.ofFn z : Multiset ℂ) = List.ofFn w :=
    (hr z).symm.trans ((congrArg Polynomial.roots h).trans (hr w))
  obtain ⟨σ, hσ⟩ := s2e_tuple_permutation_of_multiset_eq z w hm
  have hz : z = fun i => w (σ i) := funext (fun i => (hσ i).symm)
  rw [hz]
  exact hF w σ

/-- A monic polynomial has exactly one value under symmetric evaluation of its root tuples. -/
theorem s2e_monic_rootTuple_evaluation_unique {d : ℕ} {T : Type*}
    (q : Polynomial ℂ) (hq : q.Monic) (hd : q.natDegree = d)
    (F : (Fin d → ℂ) → T)
    (hF : ∀ (w : Fin d → ℂ) (σ : Equiv.Perm (Fin d)), F (fun i => w (σ i)) = F w) :
    ∃! y : T, ∃ z : Fin d → ℂ,
      q = ∏ i, (Polynomial.X - Polynomial.C (z i)) ∧ F z = y := by
  obtain ⟨z, hz⟩ := s2e_monic_polynomial_exists_root_tuple q hq hd
  refine ⟨F z, ⟨z, hz, rfl⟩, ?_⟩
  rintro y ⟨w, hw, rfl⟩
  exact s2e_rootTuple_symmetric_evaluation_eq F hF w z (hw.symm.trans hz)

/-- Every exact tuple of roots of a centred monic family remains in a prescribed small ball. -/
theorem s2e_monic_rootTuples_eventually_small {n d : ℕ}
    (c : Fin d → (Fin n → ℂ) → ℂ)
    (hc : ∀ j, ContinuousAt (c j) 0) (hc0 : ∀ j, c j 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in nhds (0 : Fin n → ℂ), ∀ z : Fin d → ℂ,
      monicPoly c a = ∏ i, (Polynomial.X - Polynomial.C (z i)) → dist z 0 < ε := by
  have hs := HodgeLean.Foundations.AnalyticDivisorAlgebraic4.spec_monicInLast_roots_small hc hc0 hε
  filter_upwards [hs] with a ha z hz
  rw [dist_zero_right, pi_norm_lt_iff hε]
  intro i
  apply ha (z i)
  rw [← (spec_monicPoly_aux c a).2.2, hz]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (z i))

/-- The full evaluation relation of a centred monic family is locally analytic. -/
theorem s2e_monic_evaluation_relation_analytic {n d b : ℕ}
    (c : Fin d → (Fin n → ℂ) → ℂ)
    (hc : ∀ j, AnalyticAt ℂ (c j) 0) (hc0 : ∀ j, c j 0 = 0)
    (F : (Fin d → ℂ) → (Fin b → ℂ)) (hF : AnalyticAt ℂ F 0) :
    HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
      {ay : (Fin n → ℂ) × (Fin b → ℂ) | ∃ z : Fin d → ℂ,
        monicPoly c ay.1 = ∏ i, (Polynomial.X - Polynomial.C (z i)) ∧ F z = ay.2}
      (0, F 0) := by
  have hm (a : Fin n → ℂ) := spec_monicPoly_aux c a
  have hz : monicPoly c 0 = ∏ i : Fin d, (Polynomial.X - Polynomial.C ((0 : Fin d → ℂ) i)) := by
    simp [monicPoly, hc0]
  obtain ⟨ρ, hρ, hproj⟩ := s2e_rootTuple_evaluation_image_analytic (monicPoly c) 0
    (fun a => le_of_eq (hm a).2.1) (gaga5b_analyticAt_coeff_monicPoly hc)
    (hm 0).1.ne_zero F 0 hz hF
  have hs := s2e_monic_rootTuples_eventually_small c (fun j => (hc j).continuousAt) hc0 hρ
  have he : ∀ᶠ ay : (Fin n → ℂ) × (Fin b → ℂ) in nhds (0, F 0),
      ∀ z : Fin d → ℂ, monicPoly c ay.1 = ∏ i, (Polynomial.X - Polynomial.C (z i)) →
        dist z 0 < ρ := (continuous_fst.tendsto (0, F 0)).eventually hs
  apply (hproj ρ hρ le_rfl).congr
  filter_upwards [he] with ay hay
  constructor
  · rintro ⟨z, _, hz, hy⟩
    exact ⟨z, hz, hy⟩
  · rintro ⟨z, hz, hy⟩
    exact ⟨z, hay z hz, hz, hy⟩

/-- Evaluate a monic family on a chosen exact root tuple, retaining every multiplicity. -/
def s2e_monicRootEvaluation {n d : ℕ} {T : Type*}
    (c : Fin d → (Fin n → ℂ) → ℂ) (F : (Fin d → ℂ) → T) (a : Fin n → ℂ) : T :=
  F (s2e_monic_polynomial_exists_root_tuple (monicPoly c a)
    (spec_monicPoly_aux c a).1 (spec_monicPoly_aux c a).2.1).choose

/-- Symmetric monic evaluation agrees with every exact tuple of roots. -/
theorem s2e_monicRootEvaluation_eq {n d : ℕ} {T : Type*}
    (c : Fin d → (Fin n → ℂ) → ℂ) (F : (Fin d → ℂ) → T)
    (hF : ∀ (w : Fin d → ℂ) (σ : Equiv.Perm (Fin d)), F (fun i => w (σ i)) = F w)
    (a : Fin n → ℂ) (z : Fin d → ℂ)
    (hz : monicPoly c a = ∏ i, (Polynomial.X - Polynomial.C (z i))) :
    s2e_monicRootEvaluation c F a = F z := by
  apply s2e_rootTuple_symmetric_evaluation_eq F hF
  exact (s2e_monic_polynomial_exists_root_tuple (monicPoly c a)
    (spec_monicPoly_aux c a).1 (spec_monicPoly_aux c a).2.1).choose_spec.symm.trans hz

/-- Symmetric analytic evaluation of a centred monic family has a locally analytic graph. -/
theorem s2e_monicRootEvaluation_graph_analytic {n d b : ℕ}
    (c : Fin d → (Fin n → ℂ) → ℂ)
    (hc : ∀ j, AnalyticAt ℂ (c j) 0) (hc0 : ∀ j, c j 0 = 0)
    (F : (Fin d → ℂ) → (Fin b → ℂ)) (hFa : AnalyticAt ℂ F 0)
    (hF : ∀ (w : Fin d → ℂ) (σ : Equiv.Perm (Fin d)), F (fun i => w (σ i)) = F w) :
    HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
      {ay : (Fin n → ℂ) × (Fin b → ℂ) | s2e_monicRootEvaluation c F ay.1 = ay.2}
      (0, s2e_monicRootEvaluation c F 0) := by
  have hz : monicPoly c 0 = ∏ i : Fin d, (Polynomial.X - Polynomial.C ((0 : Fin d → ℂ) i)) := by
    simp [monicPoly, hc0]
  rw [s2e_monicRootEvaluation_eq c F hF 0 0 hz]
  apply (s2e_monic_evaluation_relation_analytic c hc hc0 F hFa).congr
  apply Filter.Eventually.of_forall
  intro ay
  constructor
  · rintro ⟨z, hz, hy⟩
    exact (s2e_monicRootEvaluation_eq c F hF ay.1 z hz).trans hy
  · intro hy
    obtain ⟨z, hz⟩ := s2e_monic_polynomial_exists_root_tuple (monicPoly c ay.1)
      (spec_monicPoly_aux c ay.1).1 (spec_monicPoly_aux c ay.1).2.1
    exact ⟨z, hz, (s2e_monicRootEvaluation_eq c F hF ay.1 z hz).symm.trans hy⟩

/-- Symmetric root evaluation is continuous at a centred collision fibre. -/
theorem s2e_monicRootEvaluation_continuousAt {n d : ℕ} {T : Type*} [TopologicalSpace T]
    (c : Fin d → (Fin n → ℂ) → ℂ)
    (hc : ∀ j, ContinuousAt (c j) 0) (hc0 : ∀ j, c j 0 = 0)
    (F : (Fin d → ℂ) → T) (hFc : ContinuousAt F 0)
    (hF : ∀ (w : Fin d → ℂ) (σ : Equiv.Perm (Fin d)), F (fun i => w (σ i)) = F w) :
    ContinuousAt (s2e_monicRootEvaluation c F) 0 := by
  let R := fun a : Fin n → ℂ => (s2e_monic_polynomial_exists_root_tuple (monicPoly c a)
    (spec_monicPoly_aux c a).1 (spec_monicPoly_aux c a).2.1).choose
  have hR : Tendsto R (nhds 0) (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [s2e_monic_rootTuples_eventually_small c hc hc0 hε] with a ha
    exact ha (R a) (s2e_monic_polynomial_exists_root_tuple (monicPoly c a)
      (spec_monicPoly_aux c a).1 (spec_monicPoly_aux c a).2.1).choose_spec
  have hz : monicPoly c 0 = ∏ i : Fin d, (Polynomial.X - Polynomial.C ((0 : Fin d → ℂ) i)) := by
    simp [monicPoly, hc0]
  change Tendsto (s2e_monicRootEvaluation c F) (nhds 0) (nhds (s2e_monicRootEvaluation c F 0))
  rw [s2e_monicRootEvaluation_eq c F hF 0 0 hz]
  exact hFc.tendsto.comp hR

/-- Analytic orders of an exact root polynomial equal the actual tuple fibre cardinalities. -/
theorem s2e_rootTuple_analytic_order {d : ℕ} (q : Polynomial ℂ)
    (z : Fin d → ℂ) (hz : q = ∏ i, (Polynomial.X - Polynomial.C (z i))) (w : ℂ) :
    analyticOrderAt (fun v => q.eval v) w = (Fintype.card {i : Fin d // z i = w} : ℕ∞) := by
  classical
  have hq : q ≠ 0 := by
    rw [hz]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero (z i))
  have hr : q.roots = (List.ofFn z : Multiset ℂ) := by
    rw [hz]
    simpa only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
      Function.comp_def, List.prod_ofFn] using
      Polynomial.roots_multiset_prod_X_sub_C (List.ofFn z : Multiset ℂ)
  rw [HodgeLean.Foundations.AnalyticDivisorAlgebraic4.spec_analyticOrderAt_polynomial_eval hq,
    ← Polynomial.count_roots, hr]
  simp only [Multiset.coe_count]
  exact_mod_cast s2e_tuple_count_eq_fiber_card z w

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every exact local polynomial tuple represents the actual nearby canonical multiplicities. -/
theorem s2e_holomorphicFamily_local_root_multiplicities
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ i, a i • b i : b3_HolForm E C) ≠ 0)
    (p : C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (r δ : ℝ) (c : Fin d → (Fin n → ℂ) → ℂ),
      (d : ℤ) = b4c_divForm (hE := hE) (∑ i, a i • b i : b3_HolForm E C) p ∧
      0 < r ∧ r < ε ∧ 0 < δ ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) r,
        extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w ∈
          (extChartAt 𝓘(ℂ, E) p).target) ∧
      (∀ j, AnalyticOnNhd ℂ (c j) (Metric.ball a δ)) ∧
      ∀ᶠ a' in nhds a,
        (∑ i, a' i • b i : b3_HolForm E C) ≠ 0 ∧
        ∀ z : Fin d → ℂ, monicPoly c a' = ∏ i, (Polynomial.X - Polynomial.C (z i)) →
          (∀ i, z i ∈ Metric.ball (0 : ℂ) r) ∧
          ∀ w ∈ Metric.ball (0 : ℂ) r,
            (Fintype.card {i : Fin d // z i = w} : ℤ) =
              b4c_divForm (hE := hE) (∑ i, a' i • b i : b3_HolForm E C)
                ((extChartAt 𝓘(ℂ, E) p).symm
                  (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w)) := by
  obtain ⟨d, r, δ, c, hd, hr, hrε, hδ, ht, hc, he⟩ :=
    s2e_holomorphicFamily_local_polynomial hE b a hne p hε
  refine ⟨d, r, δ, c, hd, hr, hrε, hδ, ht, hc, ?_⟩
  filter_upwards [he] with a' ha'
  refine ⟨ha'.1, fun z hz => ⟨?_, ?_⟩⟩
  · intro i
    apply ha'.2.1
    rw [← (spec_monicPoly_aux c a').2.2, hz]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (z i))
  · intro w hw
    obtain ⟨m, hm, hdiv⟩ := ha'.2.2 w hw
    have hfun : (fun v => (monicPoly c a').eval v) =
        fun v => HodgeLean.Foundations.AnalyticDivisorAlgebraic4.monicInLast c (a', v) :=
      funext (spec_monicPoly_aux c a').2.2
    have hcount := s2e_rootTuple_analytic_order (monicPoly c a') z hz w
    rw [hfun, hm] at hcount
    have hnat : m = Fintype.card {i : Fin d // z i = w} := by exact_mod_cast hcount
    rw [← hnat]
    exact hdiv

/-- Local root counts give an actual subdivisor of the holomorphic differential divisor. -/
theorem s2e_holomorphic_divisor_local_tuple_le
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (hθ : θ ≠ 0)
    (p : C) (r : ℝ)
    (ht : ∀ w ∈ Metric.ball (0 : ℂ) r,
      extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w ∈ (extChartAt 𝓘(ℂ, E) p).target)
    {d : ℕ} (z : Fin d → ℂ) (hz : ∀ i, z i ∈ Metric.ball (0 : ℂ) r)
    (hm : ∀ w ∈ Metric.ball (0 : ℂ) r,
      (Fintype.card {i : Fin d // z i = w} : ℤ) = b4c_divForm (hE := hE) θ
        ((extChartAt 𝓘(ℂ, E) p).symm (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w))) :
    (∑ i, Finsupp.single
      ((extChartAt 𝓘(ℂ, E) p).symm (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE (z i)))
      (1 : ℤ)) ≤ b4c_divForm (hE := hE) θ := by
  apply s2e_tuple_divisor_le_of_injective_coordinates _
    (s2e_holomorphic_divisor_effective hE θ hθ) (Metric.ball (0 : ℂ) r)
    (fun w => (extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w)) ?_ z hz
  · intro w hw
    exact le_of_eq (hm w hw)
  · intro u hu v hv huv
    have he := (extChartAt 𝓘(ℂ, E) p).symm.injOn (ht u hu) (ht v hv) huv
    exact (b4cov_lineEquiv hE).injective (add_left_cancel he)

end HodgeLean.Foundations.Program
