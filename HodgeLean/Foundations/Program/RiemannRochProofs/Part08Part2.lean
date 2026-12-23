module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part08Part1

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

/-- RiemannRochAna: a nonzero principal coefficient vector forces the
corrected representative to have negative order at that divisor point. -/
theorem RiemannRochAna_correctedPrincipal_order_neg_of_coeff_ne [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D))
    (i : D.support) (hi : c.1 i ≠ 0) :
    meromorphicOrderAt (fun t : ℂ ↦
      RiemannRochAna_correctedPrincipal hE D c.1
        (RiemannRochAna_dbarRangeLift (E := E) (C := C)
          (RiemannRochAna_principalKernelToDbarRange hE D c))
        ((extChartAt 𝓘(ℂ, E) i.1).symm
          (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t))) 0 < 0 := by
  let u := RiemannRochAna_dbarRangeLift (E := E) (C := C)
    (RiemannRochAna_principalKernelToDbarRange hE D c)
  let A : ℂ → C := fun t ↦ (extChartAt 𝓘(ℂ, E) i.1).symm
    (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t)
  let g : ℂ → ℂ := fun t ↦ ∑ n, c.1 i n / t ^ ((n : ℕ) + 1)
  have hg : meromorphicOrderAt g 0 < 0 :=
    RiemannRochAna_polarPolynomial_order_neg _ (c.1 i) hi
  have hpcongr : (fun t ↦ RiemannRochAna_principalPartAt hE D c.1 i (A t))
      =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [(RiemannRochAna_coordinate_centered_symm_germ hE i.1).filter_mono
      nhdsWithin_le_nhds] with t ht
    simp only [RiemannRochAna_principalPartAt, g, A, ht, id_eq]
  have hp : meromorphicOrderAt
      (fun t ↦ RiemannRochAna_principalPartAt hE D c.1 i (A t)) 0 < 0 := by
    rw [meromorphicOrderAt_congr hpcongr]
    exact hg
  have hA := RiemannRochAna_centered_symm_analytic hE i.1
  have hA0 : A 0 = i.1 := by
    simp only [A, map_zero, add_zero]
    exact (extChartAt 𝓘(ℂ, E) i.1).left_inv (mem_extChartAt_source i.1)
  have hu : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (u : C → ℂ) i.1 :=
    RiemannRochAna_principalPotential_analytic hE D c.1 u
      (RiemannRochAna_principalKernelPotential_spec hE D c) i
  have huA : AnalyticAt ℂ (fun t ↦ (u : C → ℂ) (A t)) 0 := by
    have hu' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (u : C → ℂ) (A 0) := by
      rw [hA0]
      exact hu
    exact (contMDiffAt_iff_contDiffAt.mp (hu'.comp 0 hA)).analyticAt
  have hlt : meromorphicOrderAt
      (fun t ↦ RiemannRochAna_principalPartAt hE D c.1 i (A t)) 0 <
      meromorphicOrderAt (-(fun t ↦ (u : C → ℂ) (A t))) 0 := by
    apply hp.trans_le
    rw [← meromorphicOrderAt_neg]
    exact huA.meromorphicOrderAt_nonneg
  have hadd := meromorphicOrderAt_add_eq_left_of_lt huA.neg.meromorphicAt hlt
  have he : (fun t : ℂ ↦ RiemannRochAna_correctedPrincipal hE D c.1 u (A t))
      =ᶠ[𝓝[≠] 0] (fun t ↦ RiemannRochAna_principalPartAt hE D c.1 i (A t)) +
        -(fun t ↦ (u : C → ℂ) (A t)) := by
    have ht : Tendsto A (𝓝 0) (𝓝 i.1) := by
      convert hA.continuousAt.tendsto using 1
      exact congrArg (fun x ↦ 𝓝 x) hA0.symm
    filter_upwards [((RiemannRochAna_correctedPrincipal_germ hE D c.1 u i).comp_tendsto
      ht).filter_mono nhdsWithin_le_nhds] with t ht
    simpa only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg] using ht
  rw [meromorphicOrderAt_congr he, hadd]
  exact hp

/-- RiemannRochAna: a corrected principal restriction which is constant off
the divisor has zero principal data. -/
theorem RiemannRochAna_principalKernel_eq_zero_of_restriction_const
    [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D)) (a : ℂ)
    (hc : RiemannRochAna_principalKernelRestriction hE D c = fun _ ↦ a) :
    c = 0 := by
  apply Subtype.ext
  funext i
  by_contra hi
  have hneg := RiemannRochAna_correctedPrincipal_order_neg_of_coeff_ne hE D c i hi
  let A : ℂ → C := fun t ↦ (extChartAt 𝓘(ℂ, E) i.1).symm
    (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t)
  have hopen : ((D.support.erase i.1 : Finset C) : Set C)ᶜ ∈ 𝓝 i.1 :=
    ((D.support.erase i.1).finite_toSet.isClosed.isOpen_compl).mem_nhds (by simp)
  have hopen' : ∀ᶠ y in 𝓝[≠] i.1,
      y ∈ ((D.support.erase i.1 : Finset C) : Set C)ᶜ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hopen
  have haway : ∀ᶠ y in 𝓝[≠] i.1, y ∉ D.support := by
    filter_upwards [hopen',
      (self_mem_nhdsWithin : {i.1}ᶜ ∈ 𝓝[≠] i.1)] with y hy hyi
    intro hys
    have hy' : y ∉ ((D.support.erase i.1 : Finset C) : Set C) := hy
    exact hy' (show y ∈ ((D.support.erase i.1 : Finset C) : Set C) from
      Finset.mem_erase.mpr ⟨hyi, hys⟩)
  have hAaway : ∀ᶠ t in 𝓝[≠] 0, A t ∉ D.support :=
    RiemannRochAna_inverse_coordinate_punctured hE i.1 haway
  have he : (fun t : ℂ ↦
      RiemannRochAna_correctedPrincipal hE D c.1
        (RiemannRochAna_dbarRangeLift (E := E) (C := C)
          (RiemannRochAna_principalKernelToDbarRange hE D c)) (A t))
      =ᶠ[𝓝[≠] 0] fun _ ↦ a := by
    filter_upwards [hAaway] with t ht
    have hv := congrFun hc ⟨A t, ht⟩
    rw [RiemannRochAna_principalKernelRestriction_apply] at hv
    exact hv
  have hnonneg : 0 ≤ meromorphicOrderAt (fun t : ℂ ↦
      RiemannRochAna_correctedPrincipal hE D c.1
        (RiemannRochAna_dbarRangeLift (E := E) (C := C)
          (RiemannRochAna_principalKernelToDbarRange hE D c)) (A t)) 0 := by
    rw [meromorphicOrderAt_congr he]
    exact analyticAt_const.meromorphicOrderAt_nonneg
  exact (not_lt_of_ge hnonneg) hneg

/-- RiemannRochAna: the effective constant-plus-principal parameter map is
injective on a nonempty surface. -/
theorem RiemannRochAna_effectiveParameterLinear_injective
    [T2Space C] [CompactSpace C] [ConnectedSpace C] [Nonempty C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) :
    Function.Injective (RiemannRochAna_effectiveParameterLinear hE D hD) := by
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  have hcconst : RiemannRochAna_principalKernelRestriction hE D p.2 =
      fun _ ↦ -p.1 := by
    funext x
    have hx := congrArg (fun z : b4c_L (E := E) D ↦
      ((z : {x : C // x ∉ D.support} → ℂ) x)) hp
    simp only [RiemannRochAna_effectiveParameterLinear_apply, Submodule.coe_zero,
      Pi.zero_apply] at hx
    exact eq_neg_of_add_eq_zero_right hx
  have hc : p.2 = 0 :=
    RiemannRochAna_principalKernel_eq_zero_of_restriction_const hE D p.2 (-p.1) hcconst
  obtain ⟨x, hx⟩ := RiemannRochAna_exists_unmarked hE (Classical.arbitrary C)
    (fun i : D.support ↦ i.1)
  have hx' : x ∉ D.support := by
    intro hxs
    exact hx ⟨⟨x, hxs⟩, rfl⟩
  have hp0 := congrArg (fun z : b4c_L (E := E) D ↦
    ((z : {x : C // x ∉ D.support} → ℂ) ⟨x, hx'⟩)) hp
  rw [RiemannRochAna_effectiveParameterLinear_apply, hc, map_zero] at hp0
  simp only [Pi.zero_apply, add_zero, Submodule.coe_zero] at hp0
  apply Prod.ext
  · exact hp0
  · exact hc

/-- RiemannRochAna: a meromorphic germ of nonnegative order have an
analytic representative on its punctured germ. -/
theorem RiemannRochAna_analytic_extension_of_order_nonnegative
    (f : ℂ → ℂ) (hf : MeromorphicAt f 0)
    (hord : 0 ≤ meromorphicOrderAt f 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝[≠] 0] g :=
  (hf.meromorphicOrderAt_nonneg_iff).mp hord

/-- RiemannRochAna: meromorphic orders are integral, so improving beyond one
allowed polar order reaches the next integral bound. -/
theorem RiemannRochAna_order_step (n : ℕ) (m : WithTop ℤ)
    (h : (((-((n + 1 : ℕ) : ℤ) : ℤ)) : WithTop ℤ) < m) :
    (((-(n : ℤ) : ℤ)) : WithTop ℤ) ≤ m := by
  induction m using WithTop.recTopCoe with
  | top => simp
  | coe z =>
      norm_cast at h ⊢
      omega

/-- RiemannRochAna: when a germ has the lowest allowed polar order,
subtracting its leading polar monomial strictly raises that order. -/
theorem RiemannRochAna_cancel_lowest_polar_order (n : ℕ) (f : ℂ → ℂ)
    (hf : MeromorphicAt f 0)
    (ho : meromorphicOrderAt f 0 =
      (((-((n + 1 : ℕ) : ℤ) : ℤ)) : WithTop ℤ)) :
    ∃ a : ℂ, meromorphicOrderAt
      (fun t ↦ f t - a / t ^ (n + 1)) 0 >
        (((-((n + 1 : ℕ) : ℤ) : ℤ)) : WithTop ℤ) := by
  let m : ℤ := -((n + 1 : ℕ) : ℤ)
  have hom : meromorphicOrderAt f 0 = (m : WithTop ℤ) := ho
  obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hom
  refine ⟨g 0, ?_⟩
  let h : ℂ → ℂ := fun t ↦ g t - g 0
  have hha : AnalyticAt ℂ h 0 := hg.sub analyticAt_const
  have hht : Tendsto h (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [h, sub_self] using hha.continuousAt.tendsto
  have hhpos : 0 < meromorphicOrderAt h 0 :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hha.meromorphicAt).mp hht
  have he : (fun t ↦ f t - g 0 / t ^ (n + 1)) =ᶠ[𝓝[≠] 0]
      (fun t ↦ t ^ m * h t) := by
    filter_upwards [hfg, (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℂ))]
      with t ht ht0
    rw [ht]
    simp only [sub_zero, smul_eq_mul, h, m]
    rw [zpow_neg, zpow_natCast]
    rw [div_eq_mul_inv]
    ring
  rw [meromorphicOrderAt_congr he]
  change (((-((n + 1 : ℕ) : ℤ) : ℤ)) : WithTop ℤ) <
    meromorphicOrderAt ((fun t : ℂ ↦ t ^ m) * h) 0
  rw [show (fun t : ℂ ↦ t ^ m) = id ^ m by rfl]
  rw [
    meromorphicOrderAt_mul ((analyticAt_id (𝕜 := ℂ)).meromorphicAt.zpow m)
      hha.meromorphicAt,
    meromorphicOrderAt_zpow ((analyticAt_id (𝕜 := ℂ)).meromorphicAt)]
  simp only [meromorphicOrderAt_id, nsmul_eq_mul, mul_one]
  cases hq : meromorphicOrderAt h 0 with
  | top =>
      constructor <;> exact WithTop.coe_lt_top _
  | coe z =>
      rw [hq] at hhpos
      norm_cast at hhpos ⊢
      simp only [m]
      omega

/-- RiemannRochAna: one coefficient removes the lowest allowed pole and
raises the remainder to the next integral order bound. -/
theorem RiemannRochAna_raise_polar_order (n : ℕ) (f : ℂ → ℂ)
    (hf : MeromorphicAt f 0)
    (ho : (((-((n + 1 : ℕ) : ℤ) : ℤ)) : WithTop ℤ) ≤
      meromorphicOrderAt f 0) :
    ∃ a : ℂ, (((-(n : ℤ) : ℤ)) : WithTop ℤ) ≤
      meromorphicOrderAt (fun t ↦ f t - a / t ^ (n + 1)) 0 := by
  rcases ho.eq_or_lt with heq | hlt
  · obtain ⟨a, ha⟩ := RiemannRochAna_cancel_lowest_polar_order n f hf heq.symm
    exact ⟨a, RiemannRochAna_order_step n _ ha⟩
  · refine ⟨0, ?_⟩
    simpa only [zero_div, sub_zero] using RiemannRochAna_order_step n _ hlt

/-- RiemannRochAna: every germ whose pole order is bounded by `d` has a
finite principal polynomial of length `d` with analytic-order remainder. -/
theorem RiemannRochAna_extract_principal_polynomial (d : ℕ) (f : ℂ → ℂ)
    (hf : MeromorphicAt f 0)
    (ho : (((-(d : ℤ) : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt f 0) :
    ∃ c : Fin d → ℂ, 0 ≤ meromorphicOrderAt
      (fun t ↦ f t - ∑ n, c n / t ^ ((n : ℕ) + 1)) 0 := by
  induction d generalizing f with
  | zero =>
      refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
      simpa using ho
  | succ d ih =>
      obtain ⟨a, ha⟩ := RiemannRochAna_raise_polar_order d f hf (by simpa using ho)
      let f₁ : ℂ → ℂ := fun t ↦ f t - a / t ^ (d + 1)
      have hf₁ : MeromorphicAt f₁ 0 := hf.sub
        (analyticAt_const.meromorphicAt.div
          ((analyticAt_id (𝕜 := ℂ)).pow (d + 1)).meromorphicAt)
      obtain ⟨c, hc⟩ := ih f₁ hf₁ (by simpa only [f₁] using ha)
      refine ⟨Fin.lastCases a c, ?_⟩
      have he : (fun t ↦ f t - ∑ n : Fin (d + 1),
          Fin.lastCases a c n / t ^ ((n : ℕ) + 1)) =
          fun t ↦ f₁ t - ∑ n : Fin d, c n / t ^ ((n : ℕ) + 1) := by
        funext t
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.coe_castSucc, Fin.lastCases_last,
          Fin.val_last, f₁]
        ring
      rw [he]
      exact hc

/-- RiemannRochAna: a bounded meromorphic germ is a finite principal
polynomial plus an analytic punctured-germ representative. -/
theorem RiemannRochAna_principal_polynomial_decomposition (d : ℕ) (f : ℂ → ℂ)
    (hf : MeromorphicAt f 0)
    (ho : (((-(d : ℤ) : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt f 0) :
    ∃ (c : Fin d → ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 ∧
      f =ᶠ[𝓝[≠] 0] fun t ↦ (∑ n, c n / t ^ ((n : ℕ) + 1)) + g t := by
  obtain ⟨c, hc⟩ := RiemannRochAna_extract_principal_polynomial d f hf ho
  let r : ℂ → ℂ := fun t ↦ f t - ∑ n, c n / t ^ ((n : ℕ) + 1)
  have hp : MeromorphicAt (fun t : ℂ ↦ ∑ n, c n / t ^ ((n : ℕ) + 1)) 0 := by
    rw [show (fun t : ℂ ↦ ∑ n, c n / t ^ ((n : ℕ) + 1)) =
        ∑ n, fun t : ℂ ↦ c n / t ^ ((n : ℕ) + 1) by
      funext t
      simp only [Finset.sum_apply]]
    exact MeromorphicAt.sum fun n _ ↦ analyticAt_const.meromorphicAt.div
      ((analyticAt_id (𝕜 := ℂ)).pow ((n : ℕ) + 1)).meromorphicAt
  have hr : MeromorphicAt r 0 := hf.sub hp
  obtain ⟨g, hg, hrg⟩ :=
    RiemannRochAna_analytic_extension_of_order_nonnegative r hr hc
  refine ⟨c, g, hg, ?_⟩
  filter_upwards [hrg] with t ht
  dsimp only [r] at ht
  rw [← ht]
  ring

/-- RiemannRochAna: a meromorphic function satisfying an effective divisor
bound has finite principal coefficients and an analytic remainder at every
divisor point. -/
theorem RiemannRochAna_meroFun_principal_decomposition
    [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) (i : D.support) :
    ∃ (c : Fin (Int.toNat (D i.1)) → ℂ) (g : ℂ → ℂ),
      AnalyticAt ℂ g 0 ∧ RiemannRochAna_functionLocal hE F i.1 =ᶠ[𝓝[≠] 0]
        fun t ↦ (∑ n, c n / t ^ ((n : ℕ) + 1)) + g t := by
  have hm : ((-D i.1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (RiemannRochAna_functionLocal hE F i.1) 0 := by
    rw [← RiemannRochAna_ord_eq_local hE F hFn i.1]
    apply WithTop.coe_le_coe.mpr
    have hi := hord i.1
    omega
  have hnat : (Int.toNat (D i.1) : ℤ) = D i.1 := Int.toNat_of_nonneg (hD i.1)
  apply RiemannRochAna_principal_polynomial_decomposition
    (Int.toNat (D i.1)) (RiemannRochAna_functionLocal hE F i.1)
    (RiemannRochAna_sphere_map_meromorphic hE F F.property.1 i.1)
  simpa only [hnat] using hm

/-- RiemannRochAna: selected principal coefficient data of a divisor-bounded
meromorphic function. -/
noncomputable def RiemannRochAna_meroFunPrincipalData
    [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) :
    RiemannRochAna_PrincipalData D :=
  fun i ↦ Classical.choose
    (RiemannRochAna_meroFun_principal_decomposition hE D hD F hFn hord i)

/-- RiemannRochAna: the selected principal coefficients leave an analytic
local remainder. -/
theorem RiemannRochAna_meroFunPrincipalData_spec
    [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) (i : D.support) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      RiemannRochAna_functionLocal hE F i.1 =ᶠ[𝓝[≠] 0] fun t ↦
        (∑ n, RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord i n /
          t ^ ((n : ℕ) + 1)) + g t := by
  let h := RiemannRochAna_meroFun_principal_decomposition hE D hD F hFn hord i
  exact ⟨Classical.choose (Classical.choose_spec h),
    (Classical.choose_spec (Classical.choose_spec h)).1,
    (Classical.choose_spec (Classical.choose_spec h)).2⟩

/-- RiemannRochAna: the finite principal coefficient vector in an
analytic-remainder decomposition is unique. -/
theorem RiemannRochAna_principal_polynomial_unique (d : ℕ) (f : ℂ → ℂ)
    (c₁ c₂ : Fin d → ℂ) (g₁ g₂ : ℂ → ℂ)
    (hg₁ : AnalyticAt ℂ g₁ 0) (hg₂ : AnalyticAt ℂ g₂ 0)
    (h₁ : f =ᶠ[𝓝[≠] 0] fun t ↦ (∑ n, c₁ n / t ^ ((n : ℕ) + 1)) + g₁ t)
    (h₂ : f =ᶠ[𝓝[≠] 0] fun t ↦ (∑ n, c₂ n / t ^ ((n : ℕ) + 1)) + g₂ t) :
    c₁ = c₂ := by
  by_contra hc
  have hcd : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
  have hneg := RiemannRochAna_polarPolynomial_order_neg d (c₁ - c₂) hcd
  have he : (fun t : ℂ ↦ ∑ n, (c₁ - c₂) n / t ^ ((n : ℕ) + 1))
      =ᶠ[𝓝[≠] 0] fun t ↦ g₂ t - g₁ t := by
    filter_upwards [h₁, h₂] with t ht₁ ht₂
    simp only [Pi.sub_apply]
    rw [show (∑ n, (c₁ n - c₂ n) / t ^ ((n : ℕ) + 1)) =
        (∑ n, c₁ n / t ^ ((n : ℕ) + 1)) -
          ∑ n, c₂ n / t ^ ((n : ℕ) + 1) by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      exact sub_div _ _ _]
    have hh := ht₁.symm.trans ht₂
    linear_combination hh
  have hnonneg : 0 ≤ meromorphicOrderAt
      (fun t : ℂ ↦ ∑ n, (c₁ - c₂) n / t ^ ((n : ℕ) + 1)) 0 := by
    rw [meromorphicOrderAt_congr he]
    exact (hg₂.sub hg₁).meromorphicOrderAt_nonneg
  exact (not_lt_of_ge hnonneg) hneg

/-- RiemannRochAna: the assembled cutoff scalar has the prescribed principal
part germ at each divisor point. -/
theorem RiemannRochAna_principalScalar_germ [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (i : D.support) :
    RiemannRochAna_principalScalar hE D c =ᶠ[𝓝 i.1]
      RiemannRochAna_principalPartAt hE D c i := by
  have h := RiemannRochAna_correctedPrincipal_germ hE D c (fun _ ↦ 0) i
  change (fun y ↦ RiemannRochAna_principalScalar hE D c y - 0) =ᶠ[𝓝 i.1]
    (fun y ↦ RiemannRochAna_principalPartAt hE D c i y - 0) at h
  simpa only [sub_zero] using h

/-- RiemannRochAna: selected analytic remainder of a bounded meromorphic
function after removing its local principal polynomial. -/
noncomputable def RiemannRochAna_meroFunPrincipalRemainder
    [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) (i : D.support) : ℂ → ℂ :=
  Classical.choose
    (RiemannRochAna_meroFunPrincipalData_spec hE D hD F hFn hord i)

/-- RiemannRochAna: the selected local remainder is analytic and realizes
the principal decomposition germ. -/
theorem RiemannRochAna_meroFunPrincipalRemainder_spec
    [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) (i : D.support) :
    AnalyticAt ℂ (RiemannRochAna_meroFunPrincipalRemainder hE D hD F hFn hord i) 0 ∧
      RiemannRochAna_functionLocal hE F i.1 =ᶠ[𝓝[≠] 0] fun t ↦
        (∑ n, RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord i n /
          t ^ ((n : ℕ) + 1)) +
            RiemannRochAna_meroFunPrincipalRemainder hE D hD F hFn hord i t :=
  Classical.choose_spec
    (RiemannRochAna_meroFunPrincipalData_spec hE D hD F hFn hord i)

/-- RiemannRochAna: the finite-value representative minus its assembled
principal scalar, filled at divisor points by the selected analytic remainder. -/
noncomputable def RiemannRochAna_regularizedMeroFun
    [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) : C → ℂ :=
  fun y ↦ if hy : y ∈ D.support then
      RiemannRochAna_meroFunPrincipalRemainder hE D hD F hFn hord ⟨y, hy⟩ 0
    else (F y).elim 0 id - RiemannRochAna_principalScalar hE D
      (RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord) y

theorem RiemannRochAna_regularizedMeroFun_of_not_mem
    [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) (y : C) (hy : y ∉ D.support) :
    RiemannRochAna_regularizedMeroFun hE D hD F hFn hord y =
      (F y).elim 0 id - RiemannRochAna_principalScalar hE D
        (RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord) y := by
  simp only [RiemannRochAna_regularizedMeroFun, dif_neg hy]

theorem RiemannRochAna_regularizedMeroFun_of_mem
    [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) (i : D.support) :
    RiemannRochAna_regularizedMeroFun hE D hD F hFn hord i.1 =
      RiemannRochAna_meroFunPrincipalRemainder hE D hD F hFn hord i 0 := by
  simp only [RiemannRochAna_regularizedMeroFun, dif_pos i.2]

/-- RiemannRochAna: in a centered chart at a divisor point, the regularized
scalar has the selected analytic remainder as its full local germ. -/
theorem RiemannRochAna_regularizedMeroFun_centered_germ
    [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) (i : D.support) :
    (fun t : ℂ ↦ RiemannRochAna_regularizedMeroFun hE D hD F hFn hord
      ((extChartAt 𝓘(ℂ, E) i.1).symm
        (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t))) =ᶠ[𝓝 0]
      RiemannRochAna_meroFunPrincipalRemainder hE D hD F hFn hord i := by
  let A : ℂ → C := fun t ↦ (extChartAt 𝓘(ℂ, E) i.1).symm
    (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t)
  let c := RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord
  let g := RiemannRochAna_meroFunPrincipalRemainder hE D hD F hFn hord i
  have hA0 : A 0 = i.1 := by
    simp only [A, map_zero, add_zero]
    exact (extChartAt 𝓘(ℂ, E) i.1).left_inv (mem_extChartAt_source i.1)
  have hAt : Tendsto A (𝓝 0) (𝓝 i.1) := by
    have hA := RiemannRochAna_centered_symm_analytic hE i.1
    convert hA.continuousAt.tendsto using 1
    exact congrArg (fun x ↦ 𝓝 x) hA0.symm
  have hopen : ((D.support.erase i.1 : Finset C) : Set C)ᶜ ∈ 𝓝 i.1 :=
    ((D.support.erase i.1).finite_toSet.isClosed.isOpen_compl).mem_nhds (by simp)
  have hopen' : ∀ᶠ y in 𝓝[≠] i.1,
      y ∈ ((D.support.erase i.1 : Finset C) : Set C)ᶜ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hopen
  have haway : ∀ᶠ y in 𝓝[≠] i.1, y ∉ D.support := by
    filter_upwards [hopen',
      (self_mem_nhdsWithin : {i.1}ᶜ ∈ 𝓝[≠] i.1)] with y hy hyi
    intro hys
    have hy' : y ∉ ((D.support.erase i.1 : Finset C) : Set C) := hy
    exact hy' (show y ∈ ((D.support.erase i.1 : Finset C) : Set C) from
      Finset.mem_erase.mpr ⟨hyi, hys⟩)
  have hAaway : ∀ᶠ t in 𝓝[≠] 0, A t ∉ D.support :=
    RiemannRochAna_inverse_coordinate_punctured hE i.1 haway
  have hdec := (RiemannRochAna_meroFunPrincipalRemainder_spec
    hE D hD F hFn hord i).2
  have hcoord : (fun t : ℂ ↦ RiemannRochAna_coordinate hE i.1 (A t))
      =ᶠ[𝓝[≠] 0] id :=
    (RiemannRochAna_coordinate_centered_symm_germ hE i.1).filter_mono
      nhdsWithin_le_nhds
  have hscalar : (fun t : ℂ ↦ RiemannRochAna_principalScalar hE D c (A t))
      =ᶠ[𝓝[≠] 0] fun t ↦ RiemannRochAna_principalPartAt hE D c i (A t) :=
    ((RiemannRochAna_principalScalar_germ hE D c i).comp_tendsto hAt).filter_mono
      nhdsWithin_le_nhds
  have hne : (fun t : ℂ ↦ RiemannRochAna_regularizedMeroFun hE D hD F hFn hord
      (A t)) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [hAaway, hdec, hcoord, hscalar] with t ht hdt hct hst
    rw [RiemannRochAna_regularizedMeroFun_of_not_mem hE D hD F hFn hord (A t) ht,
      hst]
    change RiemannRochAna_functionLocal hE F i.1 t -
      RiemannRochAna_principalPartAt hE D c i (A t) = g t
    rw [hdt]
    simp only [RiemannRochAna_principalPartAt, hct, id_eq, c, g]
    ring
  rw [Filter.EventuallyEq] at hne ⊢
  apply mem_of_superset (insert_mem_nhds_iff.mpr hne)
  intro t ht
  rcases ht with rfl | ht
  · change RiemannRochAna_regularizedMeroFun hE D hD F hFn hord (A 0) = g 0
    rw [hA0]
    exact RiemannRochAna_regularizedMeroFun_of_mem hE D hD F hFn hord i
  · exact ht

/-- RiemannRochAna: the assembled principal scalar is real-smooth away from
the divisor support. -/
theorem RiemannRochAna_principalScalar_smooth_off_support [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (y : C) (hy : y ∉ D.support) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (RiemannRochAna_principalScalar hE D c) y := by
  change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun z ↦
    ∑ i, ∑ n, c i n * ((RiemannRochAna_divisorCutoff hE D i z : ℂ) /
      RiemannRochAna_coordinate hE i.1 z ^ ((n : ℕ) + 1))) y
  apply ContMDiffAt.sum
  intro i _
  apply ContMDiffAt.sum
  intro n _
  exact contMDiffAt_const.mul
    ((RiemannRochAna_cutoff_principalPow_smooth hE i.1
      (RiemannRochAna_divisorCutoff hE D i) n
      (RiemannRochAna_divisorCutoff_spec hE D i).1
      (RiemannRochAna_divisorCutoff_spec hE D i).2.2.1 y
      (fun h ↦ hy (h ▸ i.2))).contMDiffAt (by simp))

/-- RiemannRochAna: the regularized scalar is complex analytic at every
divisor point. -/
theorem RiemannRochAna_regularizedMeroFun_analytic_at_support
    [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) (i : D.support) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω
      (RiemannRochAna_regularizedMeroFun hE D hD F hFn hord) i.1 := by
  let z : C → ℂ := RiemannRochAna_coordinate hE i.1
  let A : ℂ → C := fun t ↦ (extChartAt 𝓘(ℂ, E) i.1).symm
    (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t)
  let g := RiemannRochAna_meroFunPrincipalRemainder hE D hD F hFn hord i
  have hz : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω z i.1 :=
    RiemannRochAna_coordinate_analytic hE i.1 i.1 (mem_extChartAt_source i.1)
  have hz0 : z i.1 = 0 := RiemannRochAna_coordinate_self hE i.1
  have hzt : Tendsto z (𝓝 i.1) (𝓝 0) := by
    convert hz.continuousAt.tendsto using 1
    exact congrArg (fun x ↦ 𝓝 x) hz0.symm
  have hc := (RiemannRochAna_regularizedMeroFun_centered_germ
    hE D hD F hFn hord i).comp_tendsto hzt
  have hs : ∀ᶠ y in 𝓝 i.1, y ∈ (extChartAt 𝓘(ℂ, E) i.1).source :=
    (isOpen_extChartAt_source i.1).mem_nhds (mem_extChartAt_source i.1)
  have hAz : (fun y ↦ A (z y)) =ᶠ[𝓝 i.1] id := by
    filter_upwards [hs] with y hy
    simp only [A, z, RiemannRochAna_coordinate, id_eq]
    rw [ContinuousLinearEquiv.apply_symm_apply,
      show extChartAt 𝓘(ℂ, E) i.1 i.1 +
          (extChartAt 𝓘(ℂ, E) i.1 y - extChartAt 𝓘(ℂ, E) i.1 i.1) =
        extChartAt 𝓘(ℂ, E) i.1 y by abel,
      (extChartAt 𝓘(ℂ, E) i.1).left_inv hy]
  have he : RiemannRochAna_regularizedMeroFun hE D hD F hFn hord =ᶠ[𝓝 i.1]
      fun y ↦ g (z y) := by
    filter_upwards [hc, hAz] with y hcy hAy
    have hAy' : A (z y) = y := by simpa only [id_eq] using hAy
    calc
      RiemannRochAna_regularizedMeroFun hE D hD F hFn hord y =
          RiemannRochAna_regularizedMeroFun hE D hD F hFn hord (A (z y)) := by
            rw [hAy']
      _ = g (z y) := by
        simpa only [Function.comp_apply, A, g] using hcy
  have hg := (RiemannRochAna_meroFunPrincipalRemainder_spec
    hE D hD F hFn hord i).1
  have hg' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g (z i.1) := by
    rw [hz0]
    exact hg.contDiffAt.contMDiffAt
  exact (hg'.comp i.1 hz).congr_of_eventuallyEq he

/-- RiemannRochAna: the regularized scalar of a divisor-bounded meromorphic
function is globally real-smooth. -/
theorem RiemannRochAna_regularizedMeroFun_smooth
    [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hfin : ∀ x, x ∉ D.support → F x ≠ OnePoint.infty)
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (RiemannRochAna_regularizedMeroFun hE D hD F hFn hord) := by
  intro y
  by_cases hy : y ∈ D.support
  · exact (b3A_contMDiffWithinAt_real
      (RiemannRochAna_regularizedMeroFun_analytic_at_support
        hE D hD F hFn hord ⟨y, hy⟩)).of_le (by simp)
  · have hn : (D.support : Set C)ᶜ ∈ 𝓝 y :=
      D.support.finite_toSet.isClosed.isOpen_compl.mem_nhds hy
    have he : RiemannRochAna_regularizedMeroFun hE D hD F hFn hord =ᶠ[𝓝 y]
        fun z ↦ (F z).elim 0 id - RiemannRochAna_principalScalar hE D
          (RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord) z := by
      filter_upwards [hn] with z hz
      exact RiemannRochAna_regularizedMeroFun_of_not_mem
        hE D hD F hFn hord z hz
    have hfinite : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
        (fun z ↦ (F z).elim 0 id) y :=
      (b3A_contMDiffWithinAt_real
        (RiemannRochAna_finiteValue_analytic F F.property.1 y (hfin y hy))).of_le (by simp)
    have hprincipal := RiemannRochAna_principalScalar_smooth_off_support hE D
      (RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord) y hy
    exact (hfinite.sub hprincipal).congr_of_eventuallyEq he

/-- RiemannRochAna: the assembled principal obstruction vanishes at each
center where the separated cutoff is locally constant. -/
theorem RiemannRochAna_principalObstructionLinear_zero_at_support [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (i : D.support) (v : E) :
    (RiemannRochAna_principalObstructionLinear hE D c).1 ⟨i.1, v⟩ = 0 := by
  rw [RiemannRochAna_principalObstructionLinear_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro n _
  by_cases hji : j = i
  · subst j
    have hz := RiemannRochAna_principalObstructionPow_zero_germ hE i.1
      (RiemannRochAna_divisorCutoff hE D i) n
      (RiemannRochAna_divisorCutoff_spec hE D i).2.1
    rw [hz.self_of_nhds v, mul_zero]
  · have hz := RiemannRochAna_principalObstructionPow_zero_germ_of_const
      hE j.1 i.1 (RiemannRochAna_divisorCutoff hE D j) n 0
      (notMem_tsupport_iff_eventuallyEq.mp
        ((RiemannRochAna_divisorCutoff_spec hE D j).2.2.2 i (Ne.symm hji)))
    rw [hz.self_of_nhds v, mul_zero]

/-- RiemannRochAna: principal data extracted from a divisor-bounded
meromorphic function have zero Dolbeault obstruction class. -/
theorem RiemannRochAna_meroFunPrincipalData_mem_kernel
    [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hfin : ∀ x, x ∉ D.support → F x ≠ OnePoint.infty)
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) :
    RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord ∈
      LinearMap.ker (RiemannRochAna_principalClassLinear hE D) := by
  let r := RiemannRochAna_regularizedMeroFun hE D hD F hFn hord
  let u : b4c_SmoothFun E C := ⟨fun y ↦ -r y,
    (RiemannRochAna_regularizedMeroFun_smooth hE D hD F hFn hfin hord).neg⟩
  apply (RiemannRochAna_principalClass_eq_zero_iff hE D _).mpr
  refine ⟨u, ?_⟩
  ext q
  obtain ⟨y, v⟩ := q
  let c := RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord
  by_cases hy : y ∈ D.support
  · have ha := RiemannRochAna_regularizedMeroFun_analytic_at_support
      hE D hD F hFn hord ⟨y, hy⟩
    have ha' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω r y := ha
    have hr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) r y :=
      (b3A_mdifferentiableAt_real (ha.mdifferentiableAt (by simp))).1
    change b4c_dbar E C (fun z ↦ -r z) ⟨y, v⟩ =
      (RiemannRochAna_principalObstructionLinear hE D c).1 ⟨y, v⟩
    rw [show (fun z ↦ -r z) = (-1 : ℂ) • r by
      funext z
      simp]
    rw [RiemannRochAna_dbar_smul_at (-1) r y hr v,
      RiemannRochAna_dbar_holomorphic_at r y (ha'.mdifferentiableAt (by simp)) v,
      RiemannRochAna_principalObstructionLinear_zero_at_support hE D c ⟨y, hy⟩ v]
    simp

  · have hn : (D.support : Set C)ᶜ ∈ 𝓝 y :=
      D.support.finite_toSet.isClosed.isOpen_compl.mem_nhds hy
    have he : (fun z ↦ -r z) =ᶠ[𝓝 y] fun z ↦
        RiemannRochAna_principalScalar hE D c z - (F z).elim 0 id := by
      filter_upwards [hn] with z hz
      dsimp only [r]
      rw [RiemannRochAna_regularizedMeroFun_of_not_mem hE D hD F hFn hord z hz]
      ring
    change b4c_dbar E C (fun z ↦ -r z) ⟨y, v⟩ =
      (RiemannRochAna_principalObstructionLinear hE D c).1 ⟨y, v⟩
    rw [RiemannRochAna_dbar_congr (E := E) (C := C) he v]
    have hp := RiemannRochAna_principalScalar_smooth_off_support hE D c y hy
    have hf := RiemannRochAna_finiteValue_analytic F F.property.1 y (hfin y hy)
    have hfr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
        (fun z ↦ (F z).elim 0 id) y :=
      (b3A_mdifferentiableAt_real (hf.mdifferentiableAt (by simp))).1
    have hneg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
        ((-1 : ℂ) • (fun z ↦ (F z).elim 0 id)) y := by
      change MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
        (fun z ↦ (-1 : ℂ) * (F z).elim 0 id) y
      exact mdifferentiableAt_const.mul hfr
    rw [show (fun z ↦ RiemannRochAna_principalScalar hE D c z - (F z).elim 0 id) =
        RiemannRochAna_principalScalar hE D c +
          (-1 : ℂ) • (fun z ↦ (F z).elim 0 id) by
      funext z
      change _ - _ = _ + (-1 : ℂ) * _
      ring,
      RiemannRochAna_dbar_add_at (RiemannRochAna_principalScalar hE D c)
        ((-1 : ℂ) • (fun z ↦ (F z).elim 0 id)) y
        (hp.mdifferentiableAt (by simp)) hneg v,
      RiemannRochAna_dbar_smul_at (-1) (fun z ↦ (F z).elim 0 id) y hfr v,
      RiemannRochAna_principalScalar_dbar hE D c y hy v,
      RiemannRochAna_dbar_holomorphic_at (fun z ↦ (F z).elim 0 id) y
        (hf.mdifferentiableAt (by simp)) v]
    simp

/-- RiemannRochAna: the explicit smooth potential associated to the selected
principal data of a bounded meromorphic function. -/
noncomputable def RiemannRochAna_meroFunPrincipalPotential
    [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hfin : ∀ x, x ∉ D.support → F x ≠ OnePoint.infty)
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) : b4c_SmoothFun E C :=
  ⟨fun y ↦ -RiemannRochAna_regularizedMeroFun hE D hD F hFn hord y,
    (RiemannRochAna_regularizedMeroFun_smooth hE D hD F hFn hfin hord).neg⟩

@[simp] theorem RiemannRochAna_meroFunPrincipalPotential_apply
    [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hfin : ∀ x, x ∉ D.support → F x ≠ OnePoint.infty)
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) (y : C) :
    (RiemannRochAna_meroFunPrincipalPotential hE D hD F hFn hfin hord : C → ℂ) y =
      -RiemannRochAna_regularizedMeroFun hE D hD F hFn hord y := rfl

/-- RiemannRochAna: the explicit principal potential differentiates to the
assembled principal obstruction. -/
theorem RiemannRochAna_meroFunPrincipalPotential_spec
    [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hfin : ∀ x, x ∉ D.support → F x ≠ OnePoint.infty)
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) :
    b4c_dbar E C (RiemannRochAna_meroFunPrincipalPotential
      hE D hD F hFn hfin hord : C → ℂ) =
      (RiemannRochAna_principalObstructionLinear hE D
        (RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord)).1 := by
  ext q
  obtain ⟨y, v⟩ := q
  let r := RiemannRochAna_regularizedMeroFun hE D hD F hFn hord
  let c := RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord
  by_cases hy : y ∈ D.support
  · have ha := RiemannRochAna_regularizedMeroFun_analytic_at_support
      hE D hD F hFn hord ⟨y, hy⟩
    have ha' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω r y := ha
    have hr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) r y :=
      (b3A_mdifferentiableAt_real (ha.mdifferentiableAt (by simp))).1
    change b4c_dbar E C (fun z ↦ -r z) ⟨y, v⟩ =
      (RiemannRochAna_principalObstructionLinear hE D c).1 ⟨y, v⟩
    rw [show (fun z ↦ -r z) = (-1 : ℂ) • r by
      funext z
      simp]
    rw [RiemannRochAna_dbar_smul_at (-1) r y hr v,
      RiemannRochAna_dbar_holomorphic_at r y (ha'.mdifferentiableAt (by simp)) v,
      RiemannRochAna_principalObstructionLinear_zero_at_support hE D c ⟨y, hy⟩ v]
    simp
  · have hn : (D.support : Set C)ᶜ ∈ 𝓝 y :=
      D.support.finite_toSet.isClosed.isOpen_compl.mem_nhds hy
    have he : (fun z ↦ -r z) =ᶠ[𝓝 y] fun z ↦
        RiemannRochAna_principalScalar hE D c z - (F z).elim 0 id := by
      filter_upwards [hn] with z hz
      dsimp only [r]
      rw [RiemannRochAna_regularizedMeroFun_of_not_mem hE D hD F hFn hord z hz]
      ring
    change b4c_dbar E C (fun z ↦ -r z) ⟨y, v⟩ =
      (RiemannRochAna_principalObstructionLinear hE D c).1 ⟨y, v⟩
    rw [RiemannRochAna_dbar_congr (E := E) (C := C) he v]
    have hp := RiemannRochAna_principalScalar_smooth_off_support hE D c y hy
    have hf := RiemannRochAna_finiteValue_analytic F F.property.1 y (hfin y hy)
    have hfr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
        (fun z ↦ (F z).elim 0 id) y :=
      (b3A_mdifferentiableAt_real (hf.mdifferentiableAt (by simp))).1
    have hneg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
        ((-1 : ℂ) • (fun z ↦ (F z).elim 0 id)) y := by
      change MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
        (fun z ↦ (-1 : ℂ) * (F z).elim 0 id) y
      exact mdifferentiableAt_const.mul hfr
    rw [show (fun z ↦ RiemannRochAna_principalScalar hE D c z - (F z).elim 0 id) =
        RiemannRochAna_principalScalar hE D c +
          (-1 : ℂ) • (fun z ↦ (F z).elim 0 id) by
      funext z
      change _ - _ = _ + (-1 : ℂ) * _
      ring,
      RiemannRochAna_dbar_add_at (RiemannRochAna_principalScalar hE D c)
        ((-1 : ℂ) • (fun z ↦ (F z).elim 0 id)) y
        (hp.mdifferentiableAt (by simp)) hneg v,
      RiemannRochAna_dbar_smul_at (-1) (fun z ↦ (F z).elim 0 id) y hfr v,
      RiemannRochAna_principalScalar_dbar hE D c y hy v,
      RiemannRochAna_dbar_holomorphic_at (fun z ↦ (F z).elim 0 id) y
        (hf.mdifferentiableAt (by simp)) v]
    simp

/-- RiemannRochAna: the selected linear principal potential differs from the
explicit regularizing potential by a constant. -/
theorem RiemannRochAna_principalPotential_sub_explicit_const
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hfin : ∀ x, x ∉ D.support → F x ≠ OnePoint.infty)
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) :
    ∃ a : ℂ,
      ((RiemannRochAna_dbarRangeLift (E := E) (C := C)
          (RiemannRochAna_principalKernelToDbarRange hE D
            ⟨RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord,
              RiemannRochAna_meroFunPrincipalData_mem_kernel
                hE D hD F hFn hfin hord⟩) -
        RiemannRochAna_meroFunPrincipalPotential hE D hD F hFn hfin hord :
          b4c_SmoothFun E C) : C → ℂ) = Function.const C a := by
  let c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D) :=
    ⟨RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord,
      RiemannRochAna_meroFunPrincipalData_mem_kernel hE D hD F hFn hfin hord⟩
  let u := RiemannRochAna_dbarRangeLift (E := E) (C := C)
    (RiemannRochAna_principalKernelToDbarRange hE D c)
  let p := RiemannRochAna_meroFunPrincipalPotential hE D hD F hFn hfin hord
  apply (RiemannRochAna_dbar_eq_zero_iff_const (u - p)).mp
  have hpneg : -p = (-1 : ℂ) • p := by
    ext y
    simp
  rw [sub_eq_add_neg, hpneg]
  calc
    b4c_dbar E C (u + (-1 : ℂ) • p) =
        b4c_dbar E C u + b4c_dbar E C ((-1 : ℂ) • p) :=
      RiemannRochAna_dbar_add u ((-1 : ℂ) • p)
    _ = b4c_dbar E C u + (-1 : ℂ) • b4c_dbar E C p := by
      rw [RiemannRochAna_dbar_smul]
    _ = 0 := by
      rw [RiemannRochAna_principalKernelPotential_spec hE D c,
        RiemannRochAna_meroFunPrincipalPotential_spec hE D hD F hFn hfin hord]
      simp [c]

/-- RiemannRochAna: a divisor-bounded meromorphic restriction is obtained
from its constant term and its selected principal data. -/
theorem RiemannRochAna_finiteValue_eq_effective_parameters
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hfin : ∀ x, x ∉ D.support → F x ≠ OnePoint.infty)
    (hord : ∀ x, 0 ≤ b4c_ord E F x + D x) :
    ∃ a : ℂ, ∀ x : {x : C // x ∉ D.support},
      (F x.1).elim 0 id = a +
        RiemannRochAna_principalKernelRestriction hE D
          ⟨RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord,
            RiemannRochAna_meroFunPrincipalData_mem_kernel
              hE D hD F hFn hfin hord⟩ x := by
  obtain ⟨a, ha⟩ := RiemannRochAna_principalPotential_sub_explicit_const
    hE D hD F hFn hfin hord
  refine ⟨a, fun x ↦ ?_⟩
  have hax := congrFun ha x.1
  rw [RiemannRochAna_principalKernelRestriction_apply]
  simp only [RiemannRochAna_correctedPrincipal,
    RiemannRochAna_meroFunPrincipalPotential_apply, Function.const_apply,
    Pi.sub_apply, Submodule.coe_sub] at hax ⊢
  rw [RiemannRochAna_regularizedMeroFun_of_not_mem
    hE D hD F hFn hord x.1 x.2] at hax
  linear_combination hax

/-- RiemannRochAna: constants together with zero-class principal data
parameterize the Riemann--Roch space of an effective divisor. -/
theorem RiemannRochAna_effectiveParameterLinear_surjective
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) :
    Function.Surjective (RiemannRochAna_effectiveParameterLinear hE D hD) := by
  intro g
  have hg : ((g : {x : C // x ∉ D.support} → ℂ) = 0) ∨
      ∃ f : b4c_MeroFun E C,
        (∃ x, f x ≠ (0 : ℂ)) ∧
        (∀ x, x ∉ D.support → f x ≠ OnePoint.infty) ∧
        (∀ x, 0 ≤ b4c_ord E f x + D x) ∧
        (g : {x : C // x ∉ D.support} → ℂ) =
          fun x ↦ (f x.1).elim 0 id := by
    have hm : (g : {x : C // x ∉ D.support} → ℂ) ∈
        (b4c_L (E := E) D : Set ({x : C // x ∉ D.support} → ℂ)) := g.property
    rw [b4c_L_eq_restrictions_aux hE D] at hm
    exact hm
  rcases hg with hg0 | ⟨F, hFn, hfin, hord, hgF⟩
  · refine ⟨0, ?_⟩
    apply Subtype.ext
    simpa using hg0.symm
  · obtain ⟨a, ha⟩ := RiemannRochAna_finiteValue_eq_effective_parameters
      hE D hD F hFn hfin hord
    let c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D) :=
      ⟨RiemannRochAna_meroFunPrincipalData hE D hD F hFn hord,
        RiemannRochAna_meroFunPrincipalData_mem_kernel hE D hD F hFn hfin hord⟩
    refine ⟨(a, c), ?_⟩
    apply Subtype.ext
    funext x
    rw [RiemannRochAna_effectiveParameterLinear_apply]
    change a + RiemannRochAna_principalKernelRestriction hE D c x =
      (g : {x : C // x ∉ D.support} → ℂ) x
    rw [hgF]
    simpa only [c] using (ha x).symm

/-- RiemannRochAna: the dimension of an effective Riemann--Roch space is one
plus the dimension of the zero-obstruction principal data. -/
theorem RiemannRochAna_effective_L_finrank
    [T2Space C] [CompactSpace C] [ConnectedSpace C] [Nonempty C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) :
    Module.finrank ℂ (b4c_L (E := E) D) = 1 +
      Module.finrank ℂ
        (LinearMap.ker (RiemannRochAna_principalClassLinear hE D)) := by
  let e := LinearEquiv.ofBijective
    (RiemannRochAna_effectiveParameterLinear hE D hD)
    ⟨RiemannRochAna_effectiveParameterLinear_injective hE D hD,
      RiemannRochAna_effectiveParameterLinear_surjective hE D hD⟩
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- RiemannRochAna: for an effective divisor, the Riemann--Roch dimension
minus the principal-obstruction cokernel dimension has the expected index. -/
theorem RiemannRochAna_effective_L_index
    [T2Space C] [CompactSpace C] [ConnectedSpace C] [Nonempty C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) :
    (Module.finrank ℂ (b4c_L (E := E) D) : ℤ) -
      Module.finrank ℂ
        (b4c_Dolbeault01 E C ⧸
          LinearMap.range (RiemannRochAna_principalClassLinear hE D)) =
      b4c_deg D - Module.finrank ℂ (b3_HolForm E C) + 1 := by
  have hL := congrArg (fun n : ℕ ↦ (n : ℤ))
    (RiemannRochAna_effective_L_finrank hE D hD)
  push_cast at hL
  have hi := RiemannRochAna_principalClass_index hE D hD
  omega

/-- RiemannRochAna: the residue pairing of finite principal data with a
holomorphic differential. -/
noncomputable def RiemannRochAna_principalResiduePairing
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (θ : b3_HolForm E C) : ℂ :=
  ∑ i, ∑ n, c i n * residue (fun z : ℂ ↦
    HurwitzPrymRR_loc (Y := C) hE θ i.1 z / z ^ ((n : ℕ) + 1)) 0

/-- RiemannRochAna: the principal residue pairing is evaluation on the
finite holomorphic jets at the divisor support. -/
theorem RiemannRochAna_principalResiduePairing_eq_jets
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (θ : b3_HolForm E C) :
    RiemannRochAna_principalResiduePairing hE D c θ =
      ∑ i, ∑ n, c i n *
        (iteratedDeriv (n : ℕ) (HurwitzPrymRR_loc (Y := C) hE θ i.1) 0 /
          ((n : ℕ).factorial : ℂ)) := by
  simp only [RiemannRochAna_principalResiduePairing]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro n _
  rw [show (fun z : ℂ ↦ HurwitzPrymRR_loc (Y := C) hE θ i.1 z /
      z ^ ((n : ℕ) + 1)) = fun z : ℂ ↦
        HurwitzPrymRR_loc (Y := C) hE θ i.1 z /
          (z - 0) ^ ((n : ℕ) + 1) by
      funext z
      rw [sub_zero],
    residue_div_sub_pow_of_analyticAt
      (RiemannRochAna_hol_loc_analytic hE θ i.1)]

/-- RiemannRochAna: a coordinate principal part extracts one normalized
holomorphic jet. -/
theorem RiemannRochAna_principalResiduePairing_single
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (i : D.support) (n : Fin (Int.toNat (D i.1)))
    (θ : b3_HolForm E C) :
    RiemannRochAna_principalResiduePairing hE D
        (Pi.single i (Pi.single n 1)) θ =
      iteratedDeriv (n : ℕ) (HurwitzPrymRR_loc (Y := C) hE θ i.1) 0 /
        ((n : ℕ).factorial : ℂ) := by
  rw [RiemannRochAna_principalResiduePairing_eq_jets]
  classical
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    rw [Finset.sum_eq_single n]
    · rw [Pi.single_eq_same, one_mul]
    · intro m hm hmn
      rw [Pi.single_eq_of_ne hmn, zero_mul]
    · simp
  · intro j hj hji
    rw [Pi.single_eq_of_ne hji]
    simp
  · simp

/-- RiemannRochAna: principal-part residues define a linear functional on
holomorphic differentials, linearly in the principal data. -/
noncomputable def RiemannRochAna_principalResidueLinear
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    RiemannRochAna_PrincipalData D →ₗ[ℂ] Module.Dual ℂ (b3_HolForm E C) where
  toFun c :=
    { toFun := RiemannRochAna_principalResiduePairing hE D c
      map_add' := by
        intro θ η
        simp only [RiemannRochAna_principalResiduePairing, Submodule.coe_add]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n _
        let f : ℂ → ℂ := fun z ↦
          HurwitzPrymRR_loc (Y := C) hE θ i.1 z / z ^ ((n : ℕ) + 1)
        let g : ℂ → ℂ := fun z ↦
          HurwitzPrymRR_loc (Y := C) hE η i.1 z / z ^ ((n : ℕ) + 1)
        rw [show (fun z : ℂ ↦
            HurwitzPrymRR_loc (Y := C) hE (θ + η) i.1 z /
              z ^ ((n : ℕ) + 1)) = f + g by
              funext z
              simp only [f, g, Pi.add_apply, HurwitzPrymRR_loc, b4cov_coef]
              ring,
          residue_add]
        · ring
        · exact (RiemannRochAna_hol_loc_analytic hE θ i.1).meromorphicAt.div
            ((analyticAt_id.pow _).meromorphicAt)
        · exact (RiemannRochAna_hol_loc_analytic hE η i.1).meromorphicAt.div
            ((analyticAt_id.pow _).meromorphicAt)
      map_smul' := by
        intro a θ
        simp only [RiemannRochAna_principalResiduePairing, Submodule.coe_smul,
          smul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [show (fun z : ℂ ↦
            HurwitzPrymRR_loc (Y := C) hE (a • θ) i.1 z /
              z ^ ((n : ℕ) + 1)) = fun z ↦ a *
                (HurwitzPrymRR_loc (Y := C) hE θ i.1 z /
                  z ^ ((n : ℕ) + 1)) by
              funext z
              simp only [HurwitzPrymRR_loc, b4cov_coef, Pi.smul_apply,
                smul_eq_mul]
              ring,
          residue_const_mul]
        rw [RingHom.id_apply]
        ring }
  map_add' c d := by
    ext θ
    change RiemannRochAna_principalResiduePairing hE D (c + d) θ =
      RiemannRochAna_principalResiduePairing hE D c θ +
        RiemannRochAna_principalResiduePairing hE D d θ
    simp only [RiemannRochAna_principalResiduePairing, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  map_smul' a c := by
    ext θ
    change RiemannRochAna_principalResiduePairing hE D (a • c) θ =
      a * RiemannRochAna_principalResiduePairing hE D c θ
    simp only [RiemannRochAna_principalResiduePairing, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring

/-- RiemannRochAna: holomorphic differentials act on allowed principal parts
through the transposed residue pairing. -/
noncomputable def RiemannRochAna_holPrincipalResidueLinear
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    b3_HolForm E C →ₗ[ℂ] Module.Dual ℂ (RiemannRochAna_PrincipalData D) :=
  (RiemannRochAna_principalResidueLinear hE D).flip

/-- RiemannRochAna: evaluation of the transposed residue map is the finite
principal residue pairing. -/
theorem RiemannRochAna_holPrincipalResidueLinear_apply
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (θ : b3_HolForm E C) (c : RiemannRochAna_PrincipalData D) :
    RiemannRochAna_holPrincipalResidueLinear hE D θ c =
      RiemannRochAna_principalResiduePairing hE D c θ := rfl

/-- RiemannRochAna: a holomorphic differential lies in the transposed
residue kernel exactly when it annihilates every allowed principal part. -/
theorem RiemannRochAna_mem_holPrincipalResidueKernel_iff
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (θ : b3_HolForm E C) :
    θ ∈ LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE D) ↔
      ∀ c : RiemannRochAna_PrincipalData D,
        RiemannRochAna_principalResiduePairing hE D c θ = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h c
    exact LinearMap.congr_fun h c
  · intro h
    apply DFunLike.ext _ _
    intro c
    exact h c

end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
