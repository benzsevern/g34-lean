module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part11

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

/-- Modified normalized kernel coefficients lie, as differential germs, in one fixed finite-dimensional space. -/
lemma RiemannRochEichler_modified_kernel_in_space
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (ha : Function.Injective a) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (q : C) (hq : q ∉ Set.range a)
    (K : C → b4c_MeroForm E C hE)
    (hK : ∀ p, p ∉ Set.range a → p ≠ q →
      b4c_res (hE := hE) (K p) p = -1 ∧ b4c_res (hE := hE) (K p) q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE (K p) (a i)) 0) ∧
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0)
    (S : Finset C) (hSa : ∀ i, a i ∈ S) (hSq : q ∈ S)
    (G : b4c_MeroFun E C) (N M : ℕ)
    (hG : ∀ r, ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt
      (RiemannRochEichler_functionLocal hE G r) 0)
    (hGout : ∀ r ∉ S, G r ≠ OnePoint.infty)
    (η : b4c_MeroForm E C hE)
    (hη : ∀ r, ((-(M : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE η r) 0)
    (hηout : ∀ r ∉ S, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE η r) 0) :
    ∃ W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ), Module.Finite ℂ W ∧
      (∀ v ∈ W, b4c_IsMeroForm hE v ∧
        ∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE v p) 0) ∧
      ∀ y ∉ S, ∃ v ∈ W, ∀ r,
        HurwitzPrymRR_loc hE v r =ᶠ[𝓝[≠] 0] (fun t ↦
          (residue (fun z ↦ HurwitzPrymRR_loc hE
            (K ((extChartAt 𝓘(ℂ, E) r).symm
              (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) y z / z) 0) *
            (RiemannRochEichler_functionLocal hE G r t - (G y).elim 0 id) *
              HurwitzPrymRR_loc hE η r t) := by
  obtain ⟨W, hfin, hW, hrep⟩ :=
    RiemannRochEichler_scalar_bounded_space hE S (N + 1) M η hη hηout
  refine ⟨W, hfin, hW, ?_⟩
  intro y hyS
  have hy : y ∉ Set.range a := by
    rintro ⟨i, rfl⟩
    exact hyS (hSa i)
  have hyq : y ≠ q := fun he ↦ hyS (he ▸ hSq)
  have hdata := RiemannRochEichler_modified_parameter_orders hE a ha b hb q y hq hy hyq
    K hK G (hGout y hyS) N hG
  let f : C → ℂ := fun p ↦ (residue (fun z ↦ HurwitzPrymRR_loc hE (K p) y z / z) 0) *
    ((G p).elim 0 id - (G y).elim 0 id)
  apply hrep f
  · intro r
    exact (hdata r).1
  · intro r
    have hc : ((-((N + 1 : ℕ) : ℤ)) : WithTop ℤ) =
        ((-((N : ℤ) + 1)) : WithTop ℤ) :=
      congrArg (fun z : ℤ ↦ (z : WithTop ℤ))
        (show -((N + 1 : ℕ) : ℤ) = -((N : ℤ) + 1) by simp only [Nat.cast_add, Nat.cast_one])
    rw [hc]
    exact (hdata r).2.1
  · intro r hr
    have hrA : r ∉ Set.range a := by
      rintro ⟨i, rfl⟩
      exact hr (hSa i)
    exact (hdata r).2.2 hrA (hGout r hr)


/-- Zeroing finitely many fibres gives a finite-dimensional space with the same differential germs. -/
lemma RiemannRochEichler_zero_finite_fibres_space [T1Space C]
    (hE : Module.finrank ℂ E = 1) (S : Set C) (hS : S.Finite)
    (W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ)) [Module.Finite ℂ W]
    (hW : ∀ w ∈ W, b4c_IsMeroForm hE w ∧
      ∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0) :
    ∃ V : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ), Module.Finite ℂ V ∧
      (∀ v ∈ V, b4c_IsMeroForm hE v ∧
        (∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE v p) 0) ∧
        ∀ p ∈ S, ∀ u, v ⟨p, u⟩ = 0) ∧
      ∀ w ∈ W, ∃ v ∈ V, ∀ p,
        HurwitzPrymRR_loc hE v p =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE w p := by
  let R : W →ₗ[ℂ] (TangentBundle 𝓘(ℂ, E) C → ℂ) :=
    { toFun := fun w t ↦ if t.1 ∈ S then 0 else w.1 t
      map_add' := by
        intro v w
        funext t
        by_cases ht : t.1 ∈ S <;> simp [ht]
      map_smul' := by
        intro c w
        funext t
        by_cases ht : t.1 ∈ S <;> simp [ht] }
  have he (w : W) : ∀ p,
      HurwitzPrymRR_loc hE (R w) p =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE w.1 p :=
    RiemannRochEichler_loc_congr_off_finite hE S hS (R w) w.1 (by
      intro p hp u
      exact if_neg hp)
  refine ⟨R.range, inferInstance, ?_, ?_⟩
  · rintro v ⟨w, rfl⟩
    have hw := hW w.1 w.property
    refine ⟨⟨?_, fun p ↦ (hw.1.2 p).congr (he w p).symm⟩, ?_, ?_⟩
    · intro p c u t
      change (if p ∈ S then _ else _) = c * (if p ∈ S then _ else _) +
        (if p ∈ S then _ else _)
      by_cases hp : p ∈ S
      · simp only [if_pos hp, mul_zero, add_zero]
      · simp only [if_neg hp]
        exact hw.1.1 p c u t
    · intro p hp
      have hz : HurwitzPrymRR_loc hE (R w) p 0 = HurwitzPrymRR_loc hE w.1 p 0 := by
        rw [RiemannRochEichler_loc_zero, RiemannRochEichler_loc_zero]
        exact if_neg hp
      exact (hw.2 p hp).congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (he w p) hz).symm
    · intro p hp u
      exact if_pos hp
  · intro w hw
    exact ⟨R ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, he ⟨w, hw⟩⟩


/-- Modified kernel germs have representatives in a fixed finite-dimensional space with zero assigned pole values. -/
lemma RiemannRochEichler_modified_kernel_regular_space
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (ha : Function.Injective a) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (q : C) (hq : q ∉ Set.range a)
    (K : C → b4c_MeroForm E C hE)
    (hK : ∀ p, p ∉ Set.range a → p ≠ q →
      b4c_res (hE := hE) (K p) p = -1 ∧ b4c_res (hE := hE) (K p) q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE (K p) (a i)) 0) ∧
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0)
    (S : Finset C) (hSa : ∀ i, a i ∈ S) (hSq : q ∈ S)
    (G : b4c_MeroFun E C) (N M : ℕ)
    (hG : ∀ r, ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt
      (RiemannRochEichler_functionLocal hE G r) 0)
    (hGout : ∀ r ∉ S, G r ≠ OnePoint.infty)
    (η : b4c_MeroForm E C hE)
    (hη : ∀ r, ((-(M : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE η r) 0)
    (hηout : ∀ r ∉ S, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE η r) 0) :
    ∃ W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ), Module.Finite ℂ W ∧
      (∀ v ∈ W, b4c_IsMeroForm hE v ∧
        (∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE v p) 0) ∧
        ∀ p ∈ S, ∀ u, v ⟨p, u⟩ = 0) ∧
      ∀ y ∉ S, ∃ v ∈ W, ∀ r,
        HurwitzPrymRR_loc hE v r =ᶠ[𝓝[≠] 0] (fun t ↦
          (residue (fun z ↦ HurwitzPrymRR_loc hE
            (K ((extChartAt 𝓘(ℂ, E) r).symm
              (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) y z / z) 0) *
            (RiemannRochEichler_functionLocal hE G r t - (G y).elim 0 id) *
              HurwitzPrymRR_loc hE η r t) := by
  obtain ⟨W, hfin, hW, hrep⟩ := RiemannRochEichler_modified_kernel_in_space hE a ha b hb q hq
    K hK S hSa hSq G N M hG hGout η hη hηout
  letI : Module.Finite ℂ W := hfin
  obtain ⟨V, hVfin, hV, hR⟩ := RiemannRochEichler_zero_finite_fibres_space hE
    (S : Set C) S.finite_toSet W hW
  refine ⟨V, hVfin, hV, ?_⟩
  intro y hy
  obtain ⟨w, hw, he⟩ := hrep y hy
  obtain ⟨v, hv, hev⟩ := hR w hw
  exact ⟨v, hv, fun r ↦ (hev r).trans (he r)⟩


/-- Evaluations away from finitely many points determine a regular differential with fixed zero pole values. -/
lemma RiemannRochEichler_evaluations_separate_off_finite [T1Space C]
    (hE : Module.finrank ℂ E = 1) (w : TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hw : HurwitzPrymRR_IsLinear w) (S T : Set C) (hS : S.Finite) (hT : T.Finite)
    (ha : ∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0)
    (hz : ∀ p ∈ S, ∀ u, w ⟨p, u⟩ = 0)
    (he : ∀ p ∉ S ∪ T, w ⟨p, b4cov_lineEquiv hE 1⟩ = 0) : w = 0 := by
  apply RiemannRochEichler_regular_zero_of_zero_germs hE w hw S ha hz
  have hf : ∀ p ∉ S ∪ T, ∀ u : TangentSpace 𝓘(ℂ, E) p, w ⟨p, u⟩ = 0 := by
    intro p hp u
    have hu : (u : E) = (b4cov_lineEquiv hE).symm u • b4cov_lineEquiv hE 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
      exact ((b4cov_lineEquiv hE).apply_symm_apply (u : E)).symm
    have hs := hw.smul p ((b4cov_lineEquiv hE).symm u) (b4cov_lineEquiv hE 1)
    rw [he p hp, mul_zero] at hs
    exact (congrArg (fun t : E ↦ w ⟨p, t⟩) hu).trans hs
  exact RiemannRochEichler_loc_congr_off_finite hE (S ∪ T) (hS.union hT) w 0 hf


/-- Separating evaluations suffice for joint analyticity of a finite-dimensional family. -/
lemma RiemannRochEichler_joint_analytic_of_separating_evaluations
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ev : X → Module.Dual ℂ V) (hsep : ∀ v, (∀ x, ev x v = 0) → v = 0)
    (J : V →ₗ[ℂ] (ℂ → ℂ)) (F : ℂ → V) (x y : ℂ)
    (hx : ∀ z, AnalyticAt ℂ (fun t ↦ ev z (F t)) x)
    (hy : ∀ v, AnalyticAt ℂ (J v) y) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ J (F z.1) z.2) (x, y) := by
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
      exact hx z
    | zero => exact analyticAt_const
    | add l m _ _ hl hm => exact hl.add hm
    | smul c l _ hl => exact hl.const_smul
  let b := Module.finBasis ℂ V
  have he (t u : ℂ) : J (F t) u = ∑ i, b.coord i (F t) * J (b i) u := by
    have h := congrArg (fun v : V ↦ J v u) (b.sum_repr (F t))
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply] using h.symm
  have hsum : AnalyticAt ℂ
      (fun z : ℂ × ℂ ↦ ∑ i, b.coord i (F z.1) * J (b i) z.2) (x, y) := by
    apply Finset.analyticAt_fun_sum
    intro i hi
    have h₁ : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ b.coord i (F z.1)) (x, y) :=
      AnalyticAt.comp (g := fun t ↦ b.coord i (F t)) (f := Prod.fst)
        (hl (b.coord i)) analyticAt_fst
    have h₂ : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ J (b i) z.2) (x, y) :=
      AnalyticAt.comp (g := J (b i)) (f := Prod.snd) (hy (b i)) analyticAt_snd
    exact h₁.mul h₂
  simpa only [← he] using hsum


/-- A regular differential family is jointly analytic when its evaluations away from a finite set are analytic. -/
lemma RiemannRochEichler_joint_analytic_differential_family [T1Space C]
    (hE : Module.finrank ℂ E = 1)
    (W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ)) [Module.Finite ℂ W]
    (S T : Set C) (hS : S.Finite) (hT : T.Finite)
    (hw : ∀ w : W, HurwitzPrymRR_IsLinear w.1)
    (ha : ∀ w : W, ∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE w.1 p) 0)
    (hz : ∀ w : W, ∀ p ∈ S, ∀ u, w.1 ⟨p, u⟩ = 0)
    (F : ℂ → W) (x : ℂ) (p : C) (hp : p ∉ S)
    (hF : ∀ r ∉ S ∪ T, AnalyticAt ℂ (fun t ↦ (F t).1 ⟨r, b4cov_lineEquiv hE 1⟩) x) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ HurwitzPrymRR_loc hE (F z.1).1 p z.2) (x, 0) := by
  let ev : {r : C // r ∉ S ∪ T} → Module.Dual ℂ W :=
    fun r ↦ (LinearMap.proj ⟨r.1, b4cov_lineEquiv hE 1⟩).comp W.subtype
  have hsep : ∀ w : W, (∀ r, ev r w = 0) → w = 0 := by
    intro w he
    apply Subtype.ext
    apply RiemannRochEichler_evaluations_separate_off_finite hE w.1 (hw w) S T hS hT
      (ha w) (hz w)
    intro r hr
    exact he ⟨r, hr⟩
  let J : W →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun w ↦ HurwitzPrymRR_loc hE w.1 p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact RiemannRochEichler_joint_analytic_of_separating_evaluations ev hsep J F x 0
    (fun r ↦ hF r.1 r.2) (fun w ↦ ha w p hp)


/-- A centred chart transition is analytic with nonzero derivative. -/
lemma RiemannRochEichler_chart_transition_unit (hE : Module.finrank ℂ E = 1)
    (p q : C) (hq : q ∈ (extChartAt 𝓘(ℂ, E) p).source) :
    let G := b4cov_expr E E (id : C → C) q p
    let T := b4cov_transport hE hE G (extChartAt 𝓘(ℂ, E) q q)
    AnalyticAt ℂ T 0 ∧ deriv T 0 ≠ 0 := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  have := FiniteDimensional.complete ℂ E
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  have hid : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (id : C → C) := contMDiff_id
  set G := b4cov_expr E E (id : C → C) q p
  set T := b4cov_transport hE hE G (extChartAt 𝓘(ℂ, E) q q)
  have hqs : q ∈ (extChartAt 𝓘(ℂ, E) q).source := mem_extChartAt_source q
  have hGan : AnalyticAt ℂ G (extChartAt 𝓘(ℂ, E) q q) :=
    b4cov_analyticAt_chart id hid q p _ ((extChartAt 𝓘(ℂ, E) q).map_source hqs)
      (by rw [(extChartAt 𝓘(ℂ, E) q).left_inv hqs]; exact hq)
  have hTan : AnalyticAt ℂ T 0 := b4cov_transport_analyticAt hE hE hGan
  have hG' : fderiv ℂ G (extChartAt 𝓘(ℂ, E) q q) ≠ 0 := by
    refine (b4cov_mfderiv_ne_zero_iff_expr id hid q p q hqs hq).1 ?_
    rw [mfderiv_id]
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv (congrArg (fun T : E →L[ℂ] E ↦ T v) h0)
  have hT' : deriv T 0 ≠ 0 := by
    rw [b4cov_transport_deriv hE hE 0 (by simpa using hGan.differentiableAt)]
    simp only [map_zero, add_zero]
    intro h0
    apply hG'
    ext v
    have h1 : fderiv ℂ G (extChartAt 𝓘(ℂ, E) q q) (b4cov_lineEquiv hE 1) = 0 := by
      simpa using congrArg (b4cov_lineEquiv hE) h0
    have hv : v = (b4cov_lineEquiv hE).symm v • b4cov_lineEquiv hE 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, ContinuousLinearEquiv.apply_symm_apply]
    rw [hv, map_smul, h1, smul_zero]
    rfl
  exact ⟨hTan, hT'⟩


/-- Coefficient values in overlapping charts differ by the derivative of the centred transition. -/
lemma RiemannRochEichler_chart_value (hE : Module.finrank ℂ E = 1)
    (w : TangentBundle 𝓘(ℂ, E) C → ℂ) (hw : HurwitzPrymRR_IsLinear w)
    (p q : C) (hq : q ∈ (extChartAt 𝓘(ℂ, E) p).source) :
    let G := b4cov_expr E E (id : C → C) q p
    let T := b4cov_transport hE hE G (extChartAt 𝓘(ℂ, E) q q)
    HurwitzPrymRR_loc hE w q 0 =
      HurwitzPrymRR_loc hE w p
        ((b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) p q - extChartAt 𝓘(ℂ, E) p p)) *
        deriv T 0 := by
  have hid : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (id : C → C) := contMDiff_id
  have he := HurwitzPrymRR_loc_pullback hE hE id hid q p hq w hw
  rw [HurwitzPrymRR_pullback_id] at he
  have hz := he.self_of_nhds
  simpa only [b4cov_transport_zero, add_zero, id_eq] using hz


/-- A fixed evaluation chart gives joint analyticity of a finite-dimensional kernel representative family. -/
lemma RiemannRochEichler_joint_analytic_chart_scaled_family [T1Space C]
    (hE : Module.finrank ℂ E = 1) (S : Set C) (hS : S.Finite)
    (W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ)) [Module.Finite ℂ W]
    (hw : ∀ w : W, HurwitzPrymRR_IsLinear w.1)
    (ha : ∀ w : W, ∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE w.1 p) 0)
    (hz : ∀ w : W, ∀ p ∈ S, ∀ u, w.1 ⟨p, u⟩ = 0)
    (K : C → b4c_MeroForm E C hE)
    (hK : ∀ r ∉ S, ∀ y ∉ S, y ≠ r → AnalyticAt ℂ (HurwitzPrymRR_loc hE (K r) y) 0)
    (G : b4c_MeroFun E C) (hG : ∀ r ∉ S, G r ≠ OnePoint.infty)
    (β : C → ℂ) (F : C → W)
    (hF : ∀ y ∉ S, ∀ r ∉ S, r ≠ y →
      (F y).1 ⟨r, b4cov_lineEquiv hE 1⟩ = HurwitzPrymRR_loc hE (K r) y 0 *
        ((G r).elim 0 id - (G y).elim 0 id) * β r)
    (e p : C) (he : e ∉ S) (hp : p ∉ S) :
    let k := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
      (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
    let d := fun t ↦ deriv (b4cov_transport hE hE
      (b4cov_expr E E (id : C → C) (k t) e) (extChartAt 𝓘(ℂ, E) (k t) (k t))) 0
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦
      HurwitzPrymRR_loc hE ((d z.1)⁻¹ • (F (k z.1)).1) p z.2) (0, 0) := by
  let k := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
    (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
  let d := fun t ↦ deriv (b4cov_transport hE hE
    (b4cov_expr E E (id : C → C) (k t) e) (extChartAt 𝓘(ℂ, E) (k t) (k t))) 0
  let A : ℂ → W := fun t ↦ (d t)⁻¹ • F (k t)
  change AnalyticAt ℂ (fun z : ℂ × ℂ ↦ HurwitzPrymRR_loc hE (A z.1).1 p z.2) (0, 0)
  apply RiemannRochEichler_joint_analytic_differential_family hE W S {e} hS (Set.finite_singleton e)
    hw ha hz A 0 p hp
  intro r hr
  have hrS : r ∉ S := fun h ↦ hr (Or.inl h)
  have hre : r ≠ e := fun h ↦ hr (Or.inr h)
  have hlin : ContinuousAt (fun t : ℂ ↦ extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t) 0 :=
    continuous_const.continuousAt.add (b4cov_lineEquiv hE).continuous.continuousAt
  have ht : ∀ᶠ t : ℂ in 𝓝 0,
      extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t ∈ (extChartAt 𝓘(ℂ, E) e).target := by
    apply hlin.preimage_mem_nhds
    simpa only [map_zero, add_zero] using
      (isOpen_extChartAt_target e).mem_nhds (mem_extChartAt_target e)
  have hk0 : k 0 = e := by simp [k]
  have hk : ContinuousAt k 0 := by
    apply ((continuousOn_extChartAt_symm e).continuousAt _).comp hlin
    apply (isOpen_extChartAt_target e).mem_nhds
    simpa only [map_zero, add_zero] using mem_extChartAt_target e
  have hav : ∀ᶠ t : ℂ in 𝓝 0, k t ∉ S ∧ k t ≠ r := by
    have h₁ : ∀ᶠ t : ℂ in 𝓝 0, k t ∉ S :=
      hk.preimage_mem_nhds (hS.isClosed.isOpen_compl.mem_nhds (by change k 0 ∉ S; rw [hk0]; exact he))
    have h₂ : ∀ᶠ t : ℂ in 𝓝 0, k t ≠ r := hk.eventually_ne (by simpa only [hk0] using Ne.symm hre)
    exact h₁.and h₂
  have han : AnalyticAt ℂ (fun t ↦ HurwitzPrymRR_loc hE (K r) e t *
      ((G r).elim 0 id - RiemannRochEichler_functionLocal hE G e t) * β r) 0 :=
    ((hK r hrS e he (Ne.symm hre)).mul
      (analyticAt_const.sub (RiemannRochEichler_functionLocal_analytic hE G e (hG e he)))).mul
      analyticAt_const
  apply han.congr
  filter_upwards [ht, hav] with t ht hav
  have hks : k t ∈ (extChartAt 𝓘(ℂ, E) e).source :=
    (extChartAt 𝓘(ℂ, E) e).map_target ht
  have hcoord : (b4cov_lineEquiv hE).symm
      (extChartAt 𝓘(ℂ, E) e (k t) - extChartAt 𝓘(ℂ, E) e e) = t := by
    rw [(extChartAt 𝓘(ℂ, E) e).right_inv ht]
    simp only [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hd : d t ≠ 0 := (RiemannRochEichler_chart_transition_unit hE e (k t) hks).2
  have hv := hF (k t) hav.1 r hrS (Ne.symm hav.2)
  have hc := RiemannRochEichler_chart_value hE (K r) (K r).property.1 e (k t) hks
  dsimp only at hc
  rw [hcoord] at hc
  change HurwitzPrymRR_loc hE (K r) e t *
      ((G r).elim 0 id - (G (k t)).elim 0 id) * β r =
    (d t)⁻¹ * (F (k t)).1 ⟨r, b4cov_lineEquiv hE 1⟩
  rw [hv, hc]
  change _ = (d t)⁻¹ * (HurwitzPrymRR_loc hE (K r) e t * d t * _ * _)
  field_simp


/-- Away from the exceptional points and the diagonal, normalized germ values are analytic in the pole parameter. -/
lemma RiemannRochEichler_normalized_parameter_analytic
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
    (r : C) (hr : r ∉ Set.range a) (hrq : r ≠ q) (hry : r ≠ y) :
    AnalyticAt ℂ (fun t ↦ residue (fun z ↦
      HurwitzPrymRR_loc hE
        (K ((extChartAt 𝓘(ℂ, E) r).symm
          (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) y z / z) 0) 0 := by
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
  have hloc := RiemannRochEichler_scalar_loc_congr_off_finite hE S hS _ _ he r
  have hfr := (RiemannRochEichler_functionLocal_nonneg_iff hE f r).mp (hfout r hr hry)
  have hm : AnalyticAt ℂ (fun t ↦
      (RiemannRochEichler_functionLocal hE f r t - (f q).elim 0 id) /
        residue (RiemannRochEichler_functionLocal hE f y) 0) 0 :=
    ((RiemannRochEichler_functionLocal_analytic hE f r hfr).sub analyticAt_const).div
      analyticAt_const hres
  apply hm.congr
  apply (eventuallyEq_nhds_of_eventuallyEq_nhdsNE hloc _).symm
  simp only [map_zero, add_zero, extChartAt_to_inv]
  exact he r (by simpa only [S, Set.mem_union, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] using And.intro hr (And.intro hrq hry))


/-- A regular representative of a modified kernel germ has its expected value away from the diagonal. -/
lemma RiemannRochEichler_modified_representative_value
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
    (r : C) (hr : r ∉ Set.range a) (hrq : r ≠ q) (hry : r ≠ y)
    (G : b4c_MeroFun E C) (hGr : G r ≠ OnePoint.infty)
    (η : b4c_MeroForm E C hE) (hη : AnalyticAt ℂ (HurwitzPrymRR_loc hE η r) 0)
    (v : TangentBundle 𝓘(ℂ, E) C → ℂ) (hv : AnalyticAt ℂ (HurwitzPrymRR_loc hE v r) 0)
    (he : HurwitzPrymRR_loc hE v r =ᶠ[𝓝[≠] 0] (fun t ↦
      (residue (fun z ↦ HurwitzPrymRR_loc hE
        (K ((extChartAt 𝓘(ℂ, E) r).symm
          (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) y z / z) 0) *
        (RiemannRochEichler_functionLocal hE G r t - (G y).elim 0 id) *
          HurwitzPrymRR_loc hE η r t)) :
    v ⟨r, b4cov_lineEquiv hE 1⟩ =
      (residue (fun z ↦ HurwitzPrymRR_loc hE (K r) y z / z) 0) *
        ((G r).elim 0 id - (G y).elim 0 id) * η ⟨r, b4cov_lineEquiv hE 1⟩ := by
  have hF := RiemannRochEichler_normalized_parameter_analytic hE a ha b hb q y hq hy hyq
    K hK r hr hrq hry
  have hG : AnalyticAt ℂ (fun t ↦ RiemannRochEichler_functionLocal hE G r t - (G y).elim 0 id) 0 :=
    (RiemannRochEichler_functionLocal_analytic hE G r hGr).sub analyticAt_const
  have hprod := (hF.mul hG).mul hη
  have hv0 := ((hv.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hprod.continuousAt).mp he).self_of_nhds
  simpa only [Pi.mul_apply, RiemannRochEichler_loc_zero, RiemannRochEichler_functionLocal,
    map_zero, add_zero, extChartAt_to_inv] using hv0


/-- Modified normalized kernel germs have finite-dimensional representatives jointly analytic in fixed local charts. -/
lemma RiemannRochEichler_joint_modified_kernel_family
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
    (S : Finset C) (hSa : ∀ i, a i ∈ S) (hSq : q ∈ S)
    (G : b4c_MeroFun E C) (N M : ℕ)
    (hG : ∀ r, ((-(N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt
      (RiemannRochEichler_functionLocal hE G r) 0)
    (hGout : ∀ r ∉ S, G r ≠ OnePoint.infty)
    (η : b4c_MeroForm E C hE)
    (hη : ∀ r, ((-(M : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE η r) 0)
    (hηout : ∀ r ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE η r) 0) :
    ∃ W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ), Module.Finite ℂ W ∧
      ∃ F : C → W,
      (∀ v ∈ W, b4c_IsMeroForm hE v ∧
        (∀ p ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE v p) 0) ∧
        ∀ p ∈ S, ∀ u, v ⟨p, u⟩ = 0) ∧
      (∀ y ∉ S, ∀ r, HurwitzPrymRR_loc hE (F y).1 r =ᶠ[𝓝[≠] 0] (fun t ↦
        (residue (fun z ↦ HurwitzPrymRR_loc hE
          (K ((extChartAt 𝓘(ℂ, E) r).symm
            (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) y z / z) 0) *
          (RiemannRochEichler_functionLocal hE G r t - (G y).elim 0 id) *
            HurwitzPrymRR_loc hE η r t)) ∧
      ∀ e ∉ S, ∀ p ∉ S,
        let k := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
          (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
        let d := fun t ↦ deriv (b4cov_transport hE hE
          (b4cov_expr E E (id : C → C) (k t) e) (extChartAt 𝓘(ℂ, E) (k t) (k t))) 0
        AnalyticAt ℂ (fun z : ℂ × ℂ ↦
          HurwitzPrymRR_loc hE ((d z.1)⁻¹ • (F (k z.1)).1) p z.2) (0, 0) := by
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
  obtain ⟨W, hfin, hW, hrep⟩ := RiemannRochEichler_modified_kernel_regular_space hE a ha b hb q hq
    K hnorm S hSa hSq G N M hG hGout η hη (fun r hr ↦ (hηout r hr).meromorphicOrderAt_nonneg)
  letI : Module.Finite ℂ W := hfin
  choose v hv hvrep using hrep
  let F : C → W := fun y ↦ if hy : y ∈ S then 0 else ⟨v y hy, hv y hy⟩
  have hF (y : C) (hy : y ∉ S) : (F y).1 = v y hy := by simp only [F, dif_neg hy]
  have hFA (y : C) (hy : y ∉ S) : y ∉ Set.range a := by
    rintro ⟨i, rfl⟩
    exact hy (hSa i)
  have hFq (y : C) (hy : y ∉ S) : y ≠ q := fun he ↦ hy (he ▸ hSq)
  refine ⟨W, hfin, F, hW, ?_, ?_⟩
  · intro y hy r
    rw [hF y hy]
    exact hvrep y hy r
  · intro e he p hp
    apply RiemannRochEichler_joint_analytic_chart_scaled_family hE (S : Set C) S.finite_toSet W
      (fun w ↦ (hW w.1 w.property).1.1) (fun w ↦ (hW w.1 w.property).2.1)
      (fun w ↦ (hW w.1 w.property).2.2) K
      (fun r hr y hy hyr ↦ (hK r (hFA r hr) (hFq r hr)).2.2.2.1 y hyr (hFq y hy))
      G hGout (fun r ↦ η ⟨r, b4cov_lineEquiv hE 1⟩) F _ e p he hp
    intro y hy r hr hry
    have hvreg := (hW (F y).1 (F y).property).2.1 r hr
    have hval := RiemannRochEichler_modified_representative_value hE a ha b hb q y hq
      (hFA y hy) (hFq y hy) K hnorm r (hFA r hr) (hFq r hr) hry G (hGout r hr)
      η (hηout r hr) (F y).1 hvreg (by rw [hF y hy]; exact hvrep y hy r)
    rw [RiemannRochEichler_residue_germ_value
      ((hK r (hFA r hr) (hFq r hr)).2.2.2.1 y (Ne.symm hry) (hFq y hy))
      Filter.EventuallyEq.rfl] at hval
    exact hval


/-- Restricting a differential family to a map graph is linear in the tangent vector. -/
lemma RiemannRochEichler_graph_linear
    (K : C → TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hK : ∀ p, HurwitzPrymRR_IsLinear (K p)) (s : C → C) :
    HurwitzPrymRR_IsLinear (fun t : TangentBundle 𝓘(ℂ, E) C ↦
      K t.1 ⟨s t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) s t.1 t.2⟩) := by
  intro p c u v
  change K p ⟨s p, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) s p (c • u + v)⟩ = _
  rw [map_add, map_smul]
  exact hK p (s p) c _ _


/-- Meromorphic separating evaluations give meromorphic graph restrictions in finite dimension. -/
lemma RiemannRochEichler_finite_family_graph_meromorphic
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ev : X → Module.Dual ℂ V) (hsep : ∀ v, (∀ z, ev z v = 0) → v = 0)
    (J : V →ₗ[ℂ] (ℂ → ℂ)) (F : ℂ → V) (x : ℂ)
    (hF : ∀ z, MeromorphicAt (fun t ↦ ev z (F t)) x)
    (hJ : ∀ v, MeromorphicAt (J v) x) :
    MeromorphicAt (fun z ↦ J (F z) z) x := by
  classical
  have hs : Submodule.span ℂ (Set.range ev) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    by_contra h
    push Not at h
    exact hv (hsep v (fun z ↦ h (ev z) ⟨z, rfl⟩))
  have hl (l : Module.Dual ℂ V) : MeromorphicAt (fun t ↦ l (F t)) x := by
    have hm : l ∈ Submodule.span ℂ (Set.range ev) := by rw [hs]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem l hm =>
      obtain ⟨z, rfl⟩ := hm
      exact hF z
    | zero => exact MeromorphicAt.const _ _
    | add l m _ _ hl hm => exact hl.add hm
    | smul c l _ hl => exact hl.const_smul c
  let b := Module.finBasis ℂ V
  let Q := fun i z ↦ b.coord i (F z) * J (b i) z
  have hQ (i : Fin (Module.finrank ℂ V)) : MeromorphicAt (Q i) x :=
    (hl (b.coord i)).mul (hJ (b i))
  have he : (fun z ↦ J (F z) z) = ∑ i, Q i := by
    funext z
    have h := congrArg (fun v : V ↦ J v z) (b.sum_repr (F z))
    simpa only [Q, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply] using h.symm
  exact he ▸ MeromorphicAt.sum (fun i hi ↦ hQ i)


/-- Fixed-chart evaluations of modified families remain meromorphic at exceptional evaluation centres. -/
lemma RiemannRochEichler_chart_scaled_evaluation_meromorphic [T1Space C]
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
    MeromorphicAt (fun t ↦ (d t)⁻¹ * F (k t) ⟨r, b4cov_lineEquiv hE 1⟩) 0 := by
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
  have hm : MeromorphicAt (fun t ↦ HurwitzPrymRR_loc hE (K r) e t *
      ((G r).elim 0 id - RiemannRochEichler_functionLocal hE G e t) * β r) 0 :=
    (((K r).property.2 e).mul ((MeromorphicAt.const _ _).sub
      (RiemannRochEichler_fun_loc_meromorphic hE G e))).mul (MeromorphicAt.const _ _)
  apply hm.congr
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


/-- A modified finite-dimensional kernel has meromorphic graph restrictions at all chart centres. -/
lemma RiemannRochEichler_modified_graph_meromorphic [T1Space C]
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
    (e p : C) (T : ℂ → ℂ) (hT : AnalyticAt ℂ T 0) (hT0 : T 0 = 0) :
    let k := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
      (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
    let d := fun t ↦ deriv (b4cov_transport hE hE
      (b4cov_expr E E (id : C → C) (k t) e) (extChartAt 𝓘(ℂ, E) (k t) (k t))) 0
    MeromorphicAt (fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (k (T z))).1) p z) 0 := by
  let k := fun t ↦ (extChartAt 𝓘(ℂ, E) e).symm
    (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE t)
  let d := fun t ↦ deriv (b4cov_transport hE hE
    (b4cov_expr E E (id : C → C) (k t) e) (extChartAt 𝓘(ℂ, E) (k t) (k t))) 0
  let A : ℂ → W := fun z ↦ (d (T z))⁻¹ • F (k (T z))
  let ev : {r : C // r ∉ S} → Module.Dual ℂ W :=
    fun r ↦ (LinearMap.proj ⟨r.1, b4cov_lineEquiv hE 1⟩).comp W.subtype
  have hsep : ∀ w : W, (∀ r, ev r w = 0) → w = 0 := by
    intro w he
    apply Subtype.ext
    apply RiemannRochEichler_evaluations_separate_off_finite hE w.1 (hw w).1 S ∅ hS
      Set.finite_empty (ha w) (hz w)
    intro r hr
    exact he ⟨r, fun h ↦ hr (Or.inl h)⟩
  let J : W →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun w ↦ HurwitzPrymRR_loc hE w.1 p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply RiemannRochEichler_finite_family_graph_meromorphic ev hsep J A 0 _ (fun w ↦ (hw w).2 p)
  intro r
  have hm := RiemannRochEichler_chart_scaled_evaluation_meromorphic hE S hS K G β
    (fun y ↦ (F y).1) hF e r.1 r.2
  change MeromorphicAt (fun t ↦ (d t)⁻¹ * (F (k t)).1 ⟨r.1, b4cov_lineEquiv hE 1⟩) 0 at hm
  have hmT : MeromorphicAt (fun t ↦ (d t)⁻¹ * (F (k t)).1 ⟨r.1, b4cov_lineEquiv hE 1⟩) (T 0) :=
    hT0.symm ▸ hm
  exact hmT.comp_analyticAt hT


/-- The graph differential has the expected pullback coefficient with a varying parameter. -/
lemma RiemannRochEichler_graph_loc
    (hE : Module.finrank ℂ E = 1)
    (K : C → TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hK : ∀ p, HurwitzPrymRR_IsLinear (K p))
    (f : C → C) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (x₀ y₀ : C)
    (hx₀ : f x₀ ∈ (extChartAt 𝓘(ℂ, E) y₀).source) :
    HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) x₀ =ᶠ[𝓝 0]
      (fun τ ↦ HurwitzPrymRR_loc hE
        (K ((extChartAt 𝓘(ℂ, E) x₀).symm
          (extChartAt 𝓘(ℂ, E) x₀ x₀ + b4cov_lineEquiv hE τ))) y₀
        ((b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) y₀ (f x₀) -
          extChartAt 𝓘(ℂ, E) y₀ y₀) +
          b4cov_transport hE hE (b4cov_expr E E f x₀ y₀) (extChartAt 𝓘(ℂ, E) x₀ x₀) τ) *
        deriv (b4cov_transport hE hE (b4cov_expr E E f x₀ y₀)
          (extChartAt 𝓘(ℂ, E) x₀ x₀)) τ) := by
  set φ := extChartAt 𝓘(ℂ, E) x₀
  set ψ := extChartAt 𝓘(ℂ, E) y₀
  set G := b4cov_expr E E f x₀ y₀
  have hx₀s : x₀ ∈ φ.source := mem_extChartAt_source x₀
  let T₀ : Set E := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source)
  have hTo : IsOpen T₀ := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) (hf.continuous.isOpen_preimage _ (isOpen_extChartAt_source _))
  have ht₀ : φ x₀ ∈ T₀ := ⟨φ.map_source hx₀s, by
    simp only [mem_preimage, φ.left_inv hx₀s]; exact hx₀⟩
  have hcont : Continuous (fun τ : ℂ ↦ φ x₀ + b4cov_lineEquiv hE τ) :=
    continuous_const.add (b4cov_lineEquiv hE).continuous
  have hev : ∀ᶠ τ in 𝓝 (0 : ℂ), φ x₀ + b4cov_lineEquiv hE τ ∈ T₀ :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hTo.mem_nhds ht₀)
  filter_upwards [hev] with τ hτ
  have hGd : DifferentiableAt ℂ G (φ x₀ + b4cov_lineEquiv hE τ) :=
    (b4cov_analyticAt_chart f hf x₀ y₀ _ hτ.1 hτ.2).differentiableAt
  have hG0 : G (φ x₀) = ψ (f x₀) := by
    show ψ (f (φ.symm (φ x₀))) = ψ (f x₀)
    rw [φ.left_inv hx₀s]
  rw [b4cov_transport_deriv hE hE τ hGd]
  have hloc : HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) x₀ τ =
      b4cov_coef (b3_pullback E E f (K (φ.symm (φ x₀ + b4cov_lineEquiv hE τ))))
        x₀ (b4cov_lineEquiv hE 1) (φ x₀ + b4cov_lineEquiv hE τ) := rfl
  rw [hloc]
  simp only [HurwitzPrymRR_loc]
  rw [HurwitzPrymRR_coef_pullback hE hE f hf x₀ y₀ _ (hK _) _ hτ.1 hτ.2]
  congr 2
  simp only [b4cov_transport, map_add, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  rw [hG0]
  abel


/-- The two chart transition factors cancel in the value identity for a modified differential representative. -/
lemma RiemannRochEichler_fixed_chart_modified_value
    (hE : Module.finrank ℂ E = 1)
    (v w η : TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hvlin : HurwitzPrymRR_IsLinear v) (hwlin : HurwitzPrymRR_IsLinear w)
    (hηlin : HurwitzPrymRR_IsLinear η)
    (p e x y : C) (hx : x ∈ (extChartAt 𝓘(ℂ, E) p).source)
    (hy : y ∈ (extChartAt 𝓘(ℂ, E) e).source) (δ : ℂ)
    (hv : v ⟨x, b4cov_lineEquiv hE 1⟩ =
      w ⟨y, b4cov_lineEquiv hE 1⟩ * δ * η ⟨x, b4cov_lineEquiv hE 1⟩) :
    let cx := (b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) p x - extChartAt 𝓘(ℂ, E) p p)
    let cy := (b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) e y - extChartAt 𝓘(ℂ, E) e e)
    let dy := deriv (b4cov_transport hE hE (b4cov_expr E E (id : C → C) y e)
      (extChartAt 𝓘(ℂ, E) y y)) 0
    HurwitzPrymRR_loc hE (dy⁻¹ • v) p cx =
      HurwitzPrymRR_loc hE w e cy * δ * HurwitzPrymRR_loc hE η p cx := by
  let cx := (b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) p x - extChartAt 𝓘(ℂ, E) p p)
  let cy := (b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) e y - extChartAt 𝓘(ℂ, E) e e)
  let dx := deriv (b4cov_transport hE hE (b4cov_expr E E (id : C → C) x p)
    (extChartAt 𝓘(ℂ, E) x x)) 0
  let dy := deriv (b4cov_transport hE hE (b4cov_expr E E (id : C → C) y e)
    (extChartAt 𝓘(ℂ, E) y y)) 0
  have hdx : dx ≠ 0 := (RiemannRochEichler_chart_transition_unit hE p x hx).2
  have hdy : dy ≠ 0 := (RiemannRochEichler_chart_transition_unit hE e y hy).2
  have hvx := RiemannRochEichler_chart_value hE v hvlin p x hx
  have hηx := RiemannRochEichler_chart_value hE η hηlin p x hx
  have hwy := RiemannRochEichler_chart_value hE w hwlin e y hy
  dsimp only at hvx hηx hwy
  rw [RiemannRochEichler_loc_zero] at hvx hηx hwy
  rw [hvx, hηx, hwy] at hv
  have he : HurwitzPrymRR_loc hE v p cx =
      HurwitzPrymRR_loc hE w e cy * dy * δ * HurwitzPrymRR_loc hE η p cx := by
    apply mul_right_cancel₀ hdx
    calc
      _ = (HurwitzPrymRR_loc hE w e cy * dy) * δ *
          (HurwitzPrymRR_loc hE η p cx * dx) := hv
      _ = _ := by ring
  change dy⁻¹ * HurwitzPrymRR_loc hE v p cx = _
  rw [he]
  field_simp
  dsimp only [cx, cy]
  ring


/-- Distinct source and target charts give the modified graph product identity. -/
lemma RiemannRochEichler_graph_modified_product_charts
    (hE : Module.finrank ℂ E = 1)
    (K F : C → TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hK : ∀ p, HurwitzPrymRR_IsLinear (K p))
    (hF : ∀ p, HurwitzPrymRR_IsLinear (F p))
    (η : TangentBundle 𝓘(ℂ, E) C → ℂ) (hη : HurwitzPrymRR_IsLinear η)
    (G : C → ℂ) (U : Set C)
    (hval : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      F y ⟨x, b4cov_lineEquiv hE 1⟩ =
        K x ⟨y, b4cov_lineEquiv hE 1⟩ * (G x - G y) * η ⟨x, b4cov_lineEquiv hE 1⟩)
    (f : C → C) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (p e : C) (hfp : f p = e)
    (hpoints : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      let x := (extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
      x ∈ U ∧ f x ∈ U ∧ x ≠ f x) :
    let k := fun z ↦ (extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
    let j := fun z ↦ (extChartAt 𝓘(ℂ, E) e).symm
      (extChartAt 𝓘(ℂ, E) e e + b4cov_lineEquiv hE z)
    let T := b4cov_transport hE hE (b4cov_expr E E f p e) (extChartAt 𝓘(ℂ, E) p p)
    let d := fun y ↦ deriv (b4cov_transport hE hE (b4cov_expr E E (id : C → C) y e)
      (extChartAt 𝓘(ℂ, E) y y)) 0
    (fun z ↦ HurwitzPrymRR_loc hE ((d (j (T z)))⁻¹ • F (j (T z))) p z * deriv T z)
      =ᶠ[𝓝[≠] 0]
    (fun z ↦ HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p z *
      (HurwitzPrymRR_loc hE η p z * (G (k z) - G (j (T z))))) := by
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
  have hloc := RiemannRochEichler_graph_loc hE K hK f hf p e (by rw [hfp]; exact hes)
  simp only [hfp, sub_self, map_zero, zero_add] at hloc
  filter_upwards [hpoints, nhdsWithin_le_nhds hnear, nhdsWithin_le_nhds hloc] with z hz hn hl
  have hcx : (b4cov_lineEquiv hE).symm (φ (k z) - φ p) = z := by
    rw [φ.right_inv hn.1, add_sub_cancel_left]
    exact (b4cov_lineEquiv hE).symm_apply_apply z
  have hT : T z = (b4cov_lineEquiv hE).symm (ψ (f (k z)) - ψ e) := by
    change (b4cov_lineEquiv hE).symm (ψ (f (k z))) -
      (b4cov_lineEquiv hE).symm (ψ (f (φ.symm (φ p)))) = _
    rw [φ.left_inv hps, hfp, map_sub]
  have hkT : j (T z) = f (k z) := by
    rw [hT]
    dsimp only [j]
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, ψ.left_inv hn.2]
  have hv := RiemannRochEichler_fixed_chart_modified_value hE (F (f (k z))) (K (k z)) η
    (hF _) (hK _) hη p e (k z) (f (k z)) (φ.map_target hn.1) hn.2
    (G (k z) - G (f (k z))) (hval _ hz.1 _ hz.2.1 hz.2.2)
  dsimp only at hv
  rw [hcx, ← hT] at hv
  change HurwitzPrymRR_loc hE
    ((deriv (b4cov_transport hE hE (b4cov_expr E E (id : C → C) (j (T z)) e)
      (extChartAt 𝓘(ℂ, E) (j (T z)) (j (T z)))) 0)⁻¹ • F (j (T z))) p z * deriv T z =
    HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p z *
      (HurwitzPrymRR_loc hE η p z * (G (k z) - G (j (T z))))
  rw [hkT, hv, hl]
  dsimp only [k, j, T, φ, ψ]
  ring


/-- A separating scalar factor transfers meromorphy from a modified kernel to its graph differential. -/
lemma RiemannRochEichler_graph_meromorphic_of_modified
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
    (p : C)
    (hη : ∀ᶠ z in 𝓝[≠] (0 : ℂ), HurwitzPrymRR_loc hE η p z ≠ 0)
    (hG : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      let x := (extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z)
      (G x).elim 0 id ≠ (G (f x)).elim 0 id) :
    MeromorphicAt (HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p) 0 := by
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
  have hD : MeromorphicAt D 0 := (η.property.2 p).mul
    ((RiemannRochEichler_fun_loc_meromorphic hE G p).sub
      (RiemannRochEichler_scalar_pullback_meromorphic hE (fun x ↦ (G x).elim 0 id)
        (RiemannRochEichler_fun_loc_meromorphic hE G) f hf p))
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
  apply (hN.div hD).congr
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


/-- The normalized third-kind family defines a global meromorphic graph differential. -/
lemma RiemannRochEichler_normalized_graph_meromorphic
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
    (f : C ≃ₜ C) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω f) (hne : f ≠ Homeomorph.refl C) :
    b4c_IsMeroForm hE (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
      ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) := by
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
  have hfi : (f : C → C) ≠ id := by
    intro h
    apply hne
    ext x
    exact congrFun h x
  obtain ⟨G, hnc, hsep⟩ := RiemannRochEichler_graph_separating_function hE f hf hfi
  obtain ⟨P, N, hP, hGo⟩ := RiemannRochEichler_function_pole_bounds hE G hnc
  obtain ⟨η, _, hη⟩ := b4c_exists_meroForm_aux (C := C) hE
  obtain ⟨M, hηo⟩ := RiemannRochEichler_uniform_form_order hE η hη
  let B := {r : C | ¬ AnalyticAt ℂ (HurwitzPrymRR_loc hE η r) 0}
  have hB : B.Finite := RiemannRochEichler_nonanalytic_finite hE η
  let A : Set C := ((Set.range a ∪ {q}) ∪ (P : Set C)) ∪ B
  have hA : A.Finite := (((Set.finite_range a).union (Set.finite_singleton q)).union
    P.finite_toSet).union hB
  let S := hA.toFinset
  have hSa : ∀ i, a i ∈ S := fun i ↦ hA.mem_toFinset.mpr (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hSq : q ∈ S := hA.mem_toFinset.mpr (Or.inl (Or.inl (Or.inr rfl)))
  have hGout : ∀ r ∉ S, G r ≠ OnePoint.infty := by
    intro r hr h
    exact hr (hA.mem_toFinset.mpr (Or.inl (Or.inr ((hP r).mpr h))))
  have hηout : ∀ r ∉ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE η r) 0 := by
    intro r hr
    by_contra h
    exact hr (hA.mem_toFinset.mpr (Or.inr h))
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
  refine ⟨RiemannRochEichler_graph_linear (fun x ↦ (K x).1) (fun x ↦ (K x).property.1) f, ?_⟩
  intro p
  apply RiemannRochEichler_graph_meromorphic_of_modified hE (S : Set C) S.finite_toSet W
    (fun w ↦ (hW w.1 w.property).1) (fun w ↦ (hW w.1 w.property).2.1)
    (fun w ↦ (hW w.1 w.property).2.2) K G η F hF f hf f.injective p _ (hsep p)
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (η.property.2 p)).mp
    (RiemannRochEichler_finite_orders hE η hη p)


end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
