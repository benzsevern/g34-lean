module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part13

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

/-- Regular fixed-chart evaluation germs give a modified graph numerator without a pole. -/
lemma RiemannRochEichler_modified_graph_nonneg [T1Space C]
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
  exact RiemannRochEichler_graph_order_bound ev hsep J A 0 0
    (fun r ↦ (hcoords r).1) (fun r ↦ (hcoords r).2)
    (fun w ↦ (ha w p hp).meromorphicAt) (fun w ↦ (ha w p hp).meromorphicOrderAt_nonneg)


/-- A regular modified numerator gives a graph differential without a pole off the diagonal. -/
lemma RiemannRochEichler_graph_nonneg_of_modified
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
    (hK : ∀ r ∉ S, r ≠ f p → AnalyticAt ℂ (HurwitzPrymRR_loc hE (K r) (f p)) 0) :
    0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE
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
  have hNo : 0 ≤ meromorphicOrderAt N 0 := by
    rw [show N = (fun z ↦ HurwitzPrymRR_loc hE ((d (T z))⁻¹ • (F (j (T z))).1) p z) * deriv T from rfl,
      meromorphicOrderAt_mul
        (RiemannRochEichler_modified_graph_meromorphic hE S hS W hw ha hz K G
          (fun r ↦ η ⟨r, b4cov_lineEquiv hE 1⟩) F hF (f p) p T hTa hT0)
        hTa.deriv.meromorphicAt]
    exact add_nonneg (RiemannRochEichler_modified_graph_nonneg hE S hS W
      (fun w ↦ (hw w).1) ha hz K G (fun r ↦ η ⟨r, b4cov_lineEquiv hE 1⟩)
      F hF (f p) p hp hGe hK T hTa hT0) hTa.deriv.meromorphicOrderAt_nonneg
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
  have hquot : 0 ≤ meromorphicOrderAt (N / D) 0 := by
    rw [meromorphicOrderAt_div hN hD.meromorphicAt, hDo, sub_zero]
    exact hNo
  suffices heq : N / D =ᶠ[𝓝[≠] (0 : ℂ)] HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p by
    rwa [← meromorphicOrderAt_congr heq]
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


/-- The normalized graph differential has no pole away from its exceptional points. -/
lemma RiemannRochEichler_normalized_graph_nonneg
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
    (hfp : f p ≠ p) (hfq : f p ≠ q) :
    0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE
      (fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
        ⟨f t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f t.1 t.2⟩) p) 0 := by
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
  apply RiemannRochEichler_graph_nonneg_of_modified hE (S : Set C) S.finite_toSet W
    (fun w ↦ (hW w.1 w.property).1) (fun w ↦ (hW w.1 w.property).2.1)
    (fun w ↦ (hW w.1 w.property).2.2) K G η F hF f hf f.injective p hpout hηa hη0
    (by rw [hGp]; exact OnePoint.coe_ne_infty _) (by rw [hGe]; exact OnePoint.coe_ne_infty _)
    (by rw [hGp, hGe]; exact zero_ne_one)
  intro r hr hre
  exact (hK r (hFA r hr) (hFq r hr)).2.2.2.1 (f p) hre.symm hfq


structure b4c_GenusZeroMapData (E C : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C] where
  toFun : C → OnePoint ℂ
  contMDiff_toFun : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω toFun
  bijective : Function.Bijective toFun
  ramIndex_one : ∀ x, b4_ramIndex E ℂ toFun x = 1

noncomputable def b4c_genusZeroMapData [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (hg : Module.finrank ℂ (b3_HolForm E C) = 0) :
    b4c_GenusZeroMapData E C := by
  let p₀ : C := Classical.choice (inferInstance : Nonempty C)
  let p : Fin (Module.finrank ℂ (b3_HolForm E C) + 1) → C := fun _ ↦ p₀
  have hp : Function.Injective p := by
    intro i j _
    apply Fin.eq_of_val_eq
    omega
  let hex := b4c_exists_meroFun_aux hE p hp
  let f := Classical.choose hex
  have hfSpec := Classical.choose_spec hex
  have hnc := hfSpec.1
  have hord := hfSpec.2
  change ∃ x y, f x ≠ f y at hnc
  change ∀ x, -(1 : ℤ) ≤ b4c_ord E f x ∧
    (x ∉ Set.range p → 0 ≤ b4c_ord E f x) at hord
  have hf := f.2.1
  have hsurj : Function.Surjective f := b4cov_surjective (by simp) f hf hnc
  let xInf := Classical.choose (hsurj OnePoint.infty)
  have hxInf := Classical.choose_spec (hsurj OnePoint.infty)
  have hinf0 : OnePoint.infty ≠ ((0 : ℂ) : OnePoint ℂ) := (OnePoint.coe_ne_infty 0).symm
  have hxInf0 : f xInf ≠ ((0 : ℂ) : OnePoint ℂ) := by rw [hxInf]; exact hinf0
  have hxInfRange : xInf ∈ Set.range p := by
    by_contra hx
    have hord0 := (hord xInf).2 hx
    have hpos : 1 ≤ b4_ramIndex E ℂ f xInf := b4cov_ramIndex_pos f hf hnc xInf
    simp only [b4c_ord] at hord0
    rw [hxInf] at hord0
    simp at hord0
    omega
  have hxInfP : xInf = p₀ := by
    let i := Classical.choose hxInfRange
    have hi := Classical.choose_spec hxInfRange
    simpa [p] using hi.symm
  have hramInf : b4_ramIndex E ℂ f xInf = 1 := by
    have hlower := (hord xInf).1
    have hpos : 1 ≤ b4_ramIndex E ℂ f xInf := b4cov_ramIndex_pos f hf hnc xInf
    simp only [b4c_ord] at hlower
    rw [hxInf] at hlower
    simp only [Int.reduceNeg, OnePoint.infty_ne_coe, ↓reduceIte, neg_le_neg_iff, Nat.cast_le_one] at hlower
    exact Nat.le_antisymm hlower hpos
  have hfiberInf : f ⁻¹' {OnePoint.infty} = {xInf} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hxrange : x ∈ Set.range p := by
        by_contra hxr
        have hord0 := (hord x).2 hxr
        have hpos : 1 ≤ b4_ramIndex E ℂ f x := b4cov_ramIndex_pos f hf hnc x
        have hx0 : f x ≠ ((0 : ℂ) : OnePoint ℂ) := by rw [hx]; exact hinf0
        simp only [b4c_ord] at hord0
        rw [hx] at hord0
        simp at hord0
        omega
      let i := Classical.choose hxrange
      have hi := Classical.choose_spec hxrange
      have hxp : x = p₀ := by simpa [p] using hi.symm
      exact hxp.trans hxInfP.symm
    · rintro rfl
      exact hxInf
  have hdegInf : b4_fiberDegree E ℂ f OnePoint.infty = 1 := by
    simp [b4_fiberDegree, hfiberInf, hramInf]
  have hdeg (y : OnePoint ℂ) : b4_fiberDegree E ℂ f y = 1 :=
    (b4cov_fiberDegree_eq hE (by simp) f hf hnc y OnePoint.infty).trans hdegInf
  have hram (x : C) : b4_ramIndex E ℂ f x = 1 := by
    have hfin := b4cov_fiber_finite hE f hf hnc (f x)
    have hxmem : x ∈ f ⁻¹' {f x} := by simp
    have hle : b4_ramIndex E ℂ f x ≤ b4_fiberDegree E ℂ f (f x) := by
      rw [b4_fiberDegree]
      rw [finsum_mem_def]
      have hsupp : Function.HasFiniteSupport
          (fun z ↦ if z ∈ f ⁻¹' {f x} then b4_ramIndex E ℂ f z else 0) := by
        apply hfin.subset
        intro z hz
        by_contra hzm
        change (if z ∈ f ⁻¹' {f x} then b4_ramIndex E ℂ f z else 0) ≠ 0 at hz
        rw [if_neg hzm] at hz
        exact hz rfl
      simpa [Set.indicator, hxmem] using
        single_le_finsum x hsupp (fun z ↦ by positivity)
    rw [hdeg] at hle
    exact Nat.le_antisymm hle (b4cov_ramIndex_pos f hf hnc x)
  have hcard (y : OnePoint ℂ) : (f ⁻¹' {y}).ncard = 1 := by
    rw [← hdeg y, b4_fiberDegree, ← finsum_one]
    exact finsum_mem_congr rfl fun x _ ↦ (hram x).symm
  have hinj : Function.Injective f := by
    intro x x' hxx'
    let a := Classical.choose (Set.ncard_eq_one.mp (hcard (f x)))
    have ha := Classical.choose_spec (Set.ncard_eq_one.mp (hcard (f x)))
    have hx : x ∈ f ⁻¹' {f x} := by simp
    have hx' : x' ∈ f ⁻¹' {f x} := by simpa [hxx']
    rw [ha] at hx hx'
    simpa using hx.trans hx'.symm
  exact ⟨f, hf, ⟨hinj, hsurj⟩, hram⟩

/-- RiemannRochAna: an effective divisor has nonnegative degree. -/
theorem RiemannRochAna_deg_nonneg (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x) :
    0 ≤ b4c_deg D := by
  classical
  exact Finset.sum_nonneg fun x _ ↦ hD x

/-- RiemannRochAna: a nonzero bounded meromorphic function forces the
bounding divisor to have nonnegative degree. -/
theorem RiemannRochAna_deg_nonneg_of_bounded_meroFun
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (F : b4c_MeroFun E C)
    (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hbound : ∀ x, 0 ≤ b4c_ord E F x + D x) :
    0 ≤ b4c_deg D := by
  have he : ∀ x, 0 ≤ (b4c_div E F + D) x := by
    intro x
    simpa only [Finsupp.add_apply, RiemannRochAna_div_apply_of_finite F
      (b4c_meroFun_orderSupport_finite_aux hE F) x] using hbound x
  have hd := RiemannRochAna_deg_nonneg (b4c_div E F + D) he
  rwa [RiemannRochAna_deg_add, b4c_deg_div_meroFun_aux hE F hFn, zero_add] at hd

/-- RiemannRochAna: a divisor of negative degree has zero section space. -/
theorem RiemannRochAna_L_eq_bot_of_deg_neg
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : b4c_deg D < 0) :
    b4c_L (E := E) D = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  have hm : g ∈ (b4c_L (E := E) D : Set _) := hg
  rw [b4c_L_eq_restrictions_aux hE D] at hm
  rcases hm with rfl | ⟨F, hFn, _, hbound, _⟩
  · exact Submodule.zero_mem _
  · exact (not_le_of_gt hD
      (RiemannRochAna_deg_nonneg_of_bounded_meroFun hE D F hFn hbound)).elim

/-- RiemannRochAna: when both form germs have finite order, the integer
order of their local quotient is the difference of the form orders. -/
theorem RiemannRochAna_hol_div_form_local_untop
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C)
    (w : b4c_MeroForm E C hE) (x : C)
    (hθ : meromorphicOrderAt (HurwitzPrymRR_loc hE θ x) 0 ≠ ⊤)
    (hw : meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    (meromorphicOrderAt (fun z : ℂ ↦
        HurwitzPrymRR_loc hE θ x z / HurwitzPrymRR_loc hE w x z) 0).untop₀ =
      b4c_ordForm (hE := hE) θ x - b4c_ordForm (hE := hE) w x := by
  rw [RiemannRochAna_hol_div_form_local_order]
  let a := (meromorphicOrderAt (HurwitzPrymRR_loc hE θ x) 0).untop₀
  let b := (meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0).untop₀
  have ha : meromorphicOrderAt (HurwitzPrymRR_loc hE θ x) 0 =
      (a : WithTop ℤ) := (WithTop.coe_untop₀_of_ne_top hθ).symm
  have hb : meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 =
      (b : WithTop ℤ) := (WithTop.coe_untop₀_of_ne_top hw).symm
  change (meromorphicOrderAt (HurwitzPrymRR_loc hE θ x) 0 -
      meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0).untop₀ = a - b
  rw [ha, hb]
  rfl

/-- RiemannRochAna: integer divisor bounds characterize nonzero forms in
the effective residue kernel. -/
theorem RiemannRochAna_mem_holKernel_iff_divisor_bound
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (θ : b3_HolForm E C) (hθ : θ ≠ 0) :
    θ ∈ LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE D) ↔
      ∀ x, D x ≤ b4c_ordForm (hE := hE) θ x := by
  constructor
  · exact RiemannRochAna_holKernel_divisor_bound hE D hD θ hθ
  · intro hb
    apply (RiemannRochAna_mem_holPrincipalResidueKernel_iff_meromorphicOrder
      hE D hD θ).mpr
    intro i
    exact (RiemannRochAna_le_hol_order_iff_le_ordForm hE θ i.1 (D i.1)
      (RiemannRochAna_hol_order_ne_top hE θ hθ i.1)).mpr (hb i.1)

/-- RiemannRochAna: the canonical bound on a form ratio detects exactly
the holomorphic forms annihilating effective principal residues. -/
theorem RiemannRochAna_mem_holKernel_iff_ratio_bound
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (θ : b3_HolForm E C) (hθ : θ ≠ 0)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    θ ∈ LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE D) ↔
      ∀ x, 0 ≤ b4c_ord E (b4c_formRatio (hE := hE) θ w) x +
        (b4c_divForm (hE := hE) w - D) x := by
  rw [RiemannRochAna_mem_holKernel_iff_divisor_bound hE D hD θ hθ]
  apply forall_congr'
  intro x
  rw [RiemannRochAna_formRatio_ord hE θ hθ w hw hgw x,
    RiemannRochAna_hol_ratio_add_canonical_sub hE θ w
      (b4c_meroForm_orderSupport_finite_aux hE w) D x]
  exact sub_nonneg.symm

/-- RiemannRochAna: taking the centered coefficient of a chart
differential recovers its defining scalar germ. -/
theorem RiemannRochAna_chartDifferential_loc
    (hE : Module.finrank ℂ E = 1) (x : C) (g : ℂ → ℂ) :
    HurwitzPrymRR_loc hE (RiemannRochAna_chartDifferential hE x g) x =ᶠ[𝓝 0] g := by
  let φ := extChartAt 𝓘(ℂ, E) x
  let L := b4cov_lineEquiv hE
  have hc : Continuous (fun z : ℂ ↦ φ x + L z) :=
    continuous_const.add L.continuous
  have htarget : φ.target ∈ 𝓝 (φ x) :=
    (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds
      (mem_extChartAt_target (I := 𝓘(ℂ, E)) x)
  have ht : ∀ᶠ z : ℂ in 𝓝 0, φ x + L z ∈ φ.target :=
    hc.continuousAt.preimage_mem_nhds (by
      simpa only [map_zero, add_zero] using htarget)
  filter_upwards [ht] with z hz
  have hy : φ.symm (φ x + L z) ∈ φ.source := φ.map_target hz
  dsimp only [HurwitzPrymRR_loc, b4cov_coef, RiemannRochAna_chartDifferential]
  rw [Bundle.Trivialization.linearMapAt_apply,
    if_pos (b4cov_mem_baseSet x _ hy), b4cov_triv_vec x _ hy]
  change g (L.symm (φ (φ.symm (φ x + L z)) - φ x)) * L.symm (L 1) = g z
  rw [φ.right_inv hz, add_sub_cancel_left, L.symm_apply_apply, L.symm_apply_apply, mul_one]

/-- RiemannRochAna: section dimensions increase with the divisor. -/
theorem RiemannRochAna_L_finrank_mono
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D B : C →₀ ℤ) (hDB : ∀ x, D x ≤ B x) :
    Module.finrank ℂ (b4c_L (E := E) D) ≤
      Module.finrank ℂ (b4c_L (E := E) B) := by
  classical
  let S := D.support ∪ B.support
  have hDS : D.support ⊆ S := Finset.subset_union_left
  have hBS : B.support ⊆ S := Finset.subset_union_right
  let f := RiemannRochAna_L_restrictOffFinset (E := E) D S hDS
  let g := RiemannRochAna_L_restrictOffFinset (E := E) B S hBS
  letI := RiemannRochAna_L_finite hE B
  let eD := LinearEquiv.ofInjective f
    (RiemannRochAna_L_restrictOffFinset_injective hE D S hDS)
  let eB := LinearEquiv.ofInjective g
    (RiemannRochAna_L_restrictOffFinset_injective hE B S hBS)
  rw [eD.finrank_eq, eB.finrank_eq]
  exact Submodule.finrank_mono
    (RiemannRochAna_L_restriction_range_mono hE D B hDB S hDS hBS)

/-- RiemannRochAna: each nonnegative local Laurent coefficient is a
linear functional on a divisor's section space. -/
noncomputable def RiemannRochAna_L_coefficientLinear
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (x : C) (n : ℕ) :
    b4c_L (E := E) D →ₗ[ℂ] ℂ where
  toFun g := residue (fun z : ℂ ↦ RiemannRochAna_L_scalarLinear D g
    ((extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE z)) / z ^ (n + 1)) 0
  map_add' g h := by
    simp only [map_add, Pi.add_apply, add_div]
    exact residue_add
      ((RiemannRochAna_L_scalar_meromorphic hE D g x).div
        ((analyticAt_id (𝕜 := ℂ)).pow (n + 1)).meromorphicAt)
      ((RiemannRochAna_L_scalar_meromorphic hE D h x).div
        ((analyticAt_id (𝕜 := ℂ)).pow (n + 1)).meromorphicAt)
  map_smul' a g := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_div_assoc, residue_const_mul]

/-- RiemannRochAna: the principal-class cokernel and the kernel of its dual
have the same dimension. -/
theorem RiemannRochAna_principalClass_cokernel_eq_dualKernel
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    Module.finrank ℂ
        (b4c_Dolbeault01 E C ⧸
          LinearMap.range (RiemannRochAna_principalClassLinear hE D)) =
      Module.finrank ℂ
        (LinearMap.ker (RiemannRochAna_principalClassLinear hE D).dualMap) := by
  letI := (b4c_dolbeault_finite_aux (E := E) (C := C) hE).1
  have hq := (LinearMap.range
    (RiemannRochAna_principalClassLinear hE D)).finrank_quotient_add_finrank
  have hk := LinearMap.finrank_range_add_finrank_ker
    (RiemannRochAna_principalClassLinear hE D).dualMap
  rw [Subspace.dual_finrank_eq,
    LinearMap.finrank_range_dualMap_eq_finrank_range] at hk
  omega

end RiemannRochAnaMeromorphicDifferential
theorem b4c_deg_canonical_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    b4c_deg (b4c_divForm (hE := hE) w) =
      2 * (Module.finrank ℂ (b3_HolForm E C) : ℤ) - 2 := by
  have hK := b4c_riemannRoch_aux hE (b4c_divForm (hE := hE) w) w hw hgw
  have h0 := b4c_riemannRoch_aux hE (0 : C →₀ ℤ) w hw hgw
  rw [sub_self] at hK
  have hdeg0 : b4c_deg (0 : C →₀ ℤ) = 0 := by simp [b4c_deg]
  rw [hdeg0] at h0
  rw [sub_zero] at h0
  omega

theorem b4c_genusZero_equiv_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (hg : Module.finrank ℂ (b3_HolForm E C) = 0) :
    ∃ e : C ≃ₜ OnePoint ℂ, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω e ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω e.symm := by
  let d := b4c_genusZeroMapData hE hg
  let e : C ≃ₜ OnePoint ℂ := d.contMDiff_toFun.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective d.toFun d.bijective)
  refine ⟨e, d.contMDiff_toFun, ?_⟩
  have hfd : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω e := d.contMDiff_toFun
  have hram : ∀ x, b4_ramIndex E ℂ e x = 1 := d.ramIndex_one
  have hEfd : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  letI : FiniteDimensional ℂ E := hEfd
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  intro y
  let x := e.symm y
  have hexy : e x = y := e.apply_symm_apply y
  have hDne : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) e x ≠ 0 :=
    (b4cov_ramIndex_eq_one_iff e hfd x).mp (hram x)
  have hsrc : x ∈ (chartAt E x).source := mem_chart_source E x
  have htgt : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  let q : OpenPartialHomeomorph E ℂ :=
    ((chartAt E x).symm.trans e.toOpenPartialHomeomorph).trans (chartAt ℂ y)
  have ha : chartAt E x x ∈ q.source := by
    simp [q, hsrc, hexy]
  have hqa : q (chartAt E x x) = chartAt ℂ y y := by
    simp [q, hexy, hsrc, htgt]
  have hqt : chartAt ℂ y y ∈ q.target := by
    rw [← hqa]
    exact q.map_source ha
  have han : AnalyticAt ℂ q (chartAt E x x) := by
    have h := b4cov_analyticAt_chart e hfd x y (chartAt E x x)
      ((extChartAt 𝓘(ℂ, E) x).map_source (by rw [extChartAt_source]; exact hsrc))
      (by simpa [hexy] using htgt)
    simpa [q, extChartAt_coe, extChartAt_coe_symm] using h
  have hqDne : fderiv ℂ q (chartAt E x x) ≠ 0 := by
    have h := (b4cov_mfderiv_eq_zero_iff e hfd x x (by rw [extChartAt_source]; exact hsrc)
      (by simpa [hexy] using htgt)).not.mp hDne
    simpa [q, hexy, extChartAt_coe, extChartAt_coe_symm] using h
  have hbij := b4cov_bijective_of_ne_zero hE (by simp) _ hqDne
  let De : E ≃L[ℂ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℂ q (chartAt E x x) : E →ₗ[ℂ] ℂ) hbij).toContinuousLinearEquiv
  have hder : HasFDerivAt q (De : E →L[ℂ] ℂ) (chartAt E x x) := by
    have h := han.differentiableAt.hasFDerivAt
    convert h using 1
    ext v
    rfl
  have hqi : ContDiffAt ℂ ω q.symm (chartAt ℂ y y) := by
    rw [← hqa]
    have hsymm : q.symm (q (chartAt E x x)) = chartAt E x x := q.left_inv ha
    exact q.contDiffAt_symm (q.map_source ha) (by simpa [hsymm] using hder)
      (by simpa [hsymm] using han.contDiffAt)
  apply (contMDiffAt_iff_of_mem_source htgt hsrc).2
  refine ⟨e.symm.continuous.continuousAt, ?_⟩
  have heq : Filter.EventuallyEq (nhds (chartAt ℂ y y))
      (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) y e.symm) q.symm := by
    filter_upwards [q.open_target.mem_nhds hqt] with z hz
    simp [q, x, extChartAt_coe, extChartAt_coe_symm]
  exact (hqi.congr_of_eventuallyEq heq).contDiffWithinAt

theorem b4c_riemannHurwitz_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {E' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℂ, E') ω Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] (hE' : Module.finrank ℂ E' = 1) (f : C → Y)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ω f) (hnc : ∃ x x', f x ≠ f x') (y : Y) :
    2 * (Module.finrank ℂ (b3_HolForm E C) : ℤ) - 2 = b4_fiberDegree E E' f y *
      (2 * (Module.finrank ℂ (b3_HolForm E' Y) : ℤ) - 2) + ∑ᶠ x : C, ((b4_ramIndex E E' f x : ℤ) - 1) := by
  classical
  letI : FiniteDimensional ℂ E' := Module.finite_of_finrank_eq_succ hE'
  letI : CompleteSpace E' := FiniteDimensional.complete ℂ E'
  obtain ⟨w, hw, hgw⟩ := b4c_exists_meroForm_aux (C := Y) hE'
  let v : b4c_MeroForm E C hE := ⟨b4c_pullback (hE := hE) (hE' := hE') f w,
    b4c_pullback_isMeroForm_aux hE hE' f hf hnc w⟩
  let K := b4c_divForm (hE := hE') w
  have hK (x : Y) : ((K x : ℤ) : WithTop ℤ) =
      meromorphicOrderAt (HurwitzPrymRR_loc hE' w x) 0 :=
    RiemannRochAna_coe_divForm_apply hE' w
      (b4c_meroForm_orderSupport_finite_aux hE' w) x
      (b4c_meroForm_order_ne_top hE' w hgw x)
  have ho (x : C) : meromorphicOrderAt (HurwitzPrymRR_loc hE v x) 0 =
      ((K (f x) * (b4_ramIndex E E' f x : ℤ) +
        ((b4_ramIndex E E' f x : ℤ) - 1) : ℤ) : WithTop ℤ) := by
    have h := HurwitzPrymRR_ord_pullback hE hE' f hf hnc x w w.property.1
      (w.property.2 (f x))
    rw [← hK] at h
    simpa only [v, b4c_pullback, WithTop.coe_add, WithTop.coe_mul] using h
  have hvo (x : C) : meromorphicOrderAt (HurwitzPrymRR_loc hE v x) 0 ≠ ⊤ := by
    rw [ho]; exact WithTop.coe_ne_top
  have hgv : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE v x) 0 ≠ ⊤ :=
    ⟨Classical.arbitrary C, hvo (Classical.arbitrary C)⟩
  have hv : (v : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0 := by
    intro hh
    have ht := hvo (Classical.arbitrary C)
    rw [hh] at ht
    apply ht
    change meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) 0 = ⊤
    rw [meromorphicOrderAt_const, if_pos rfl]
  let V := b4c_divForm (hE := hE) v
  have hdiv (x : C) : V x = K (f x) * (b4_ramIndex E E' f x : ℤ) +
      ((b4_ramIndex E E' f x : ℤ) - 1) := by
    apply WithTop.coe_injective
    exact (RiemannRochAna_coe_divForm_apply hE v
      (b4c_meroForm_orderSupport_finite_aux hE v) x (hvo x)).trans (ho x)
  let A : Y → C → ℤ := fun z x ↦ if f x = z then (b4_ramIndex E E' f x : ℤ) else 0
  have hAf (z : Y) : Function.HasFiniteSupport (A z) :=
    (b4cov_fiber_finite hE f hf hnc z).subset (by
      intro x hx
      by_contra hn
      exact hx (if_neg (by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hn)))
  have hAs (z : Y) : ∑ᶠ x, A z x = (b4_fiberDegree E E' f y : ℤ) := by
    rw [← b4cov_fiberDegree_eq hE hE' f hf hnc z y, b4_fiberDegree,
      Nat.cast_finsum_mem (b4cov_fiber_finite hE f hf hnc z), finsum_mem_def]
    apply finsum_congr
    intro x
    simp only [A, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
  let P : C → ℤ := fun x ↦ K (f x) * (b4_ramIndex E E' f x : ℤ)
  have hP (x : C) : P x = ∑ z ∈ K.support, K z * A z x := by
    simp only [A, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hx
    · rfl
    · simp only [P, Finsupp.notMem_support_iff.mp hx, zero_mul]
  have hPf : Function.HasFiniteSupport P := by
    have hh := Function.HasFiniteSupport.sum
      (fun z ↦ Function.HasFiniteSupport.mul_right (fun _ ↦ K z) (hAf z)) K.support
    simpa only [Pi.mul_apply, ← hP] using hh
  have hPs : ∑ᶠ x, P x = (b4_fiberDegree E E' f y : ℤ) * b4c_deg K := by
    simp_rw [hP]
    rw [finsum_sum_comm K.support (fun x z ↦ K z * A z x)
      (fun z _ ↦ Function.HasFiniteSupport.mul_right (fun _ ↦ K z) (hAf z))]
    simp_rw [← mul_finsum, hAs]
    rw [← Finset.sum_mul]
    exact mul_comm _ _
  have hVf : Function.HasFiniteSupport (fun x ↦ V x) := V.hasFiniteSupport
  have hRf : Function.HasFiniteSupport (fun x ↦ (b4_ramIndex E E' f x : ℤ) - 1) := by
    have hh := hVf.sub hPf
    convert hh using 1
    ext x
    dsimp only [P, Pi.sub_apply]
    rw [hdiv]
    ring
  have hVs : (∑ᶠ x, V x) = b4c_deg V := by
    exact finsum_eq_finsetSum_of_support_subset _ (by
      intro x hx
      exact Finsupp.mem_support_iff.mpr hx)
  have hsum : b4c_deg V = (b4_fiberDegree E E' f y : ℤ) * b4c_deg K +
      ∑ᶠ x : C, ((b4_ramIndex E E' f x : ℤ) - 1) := by
    rw [← hVs]
    simp_rw [hdiv]
    rw [finsum_add_distrib hPf hRf, hPs]
  rw [b4c_deg_canonical_aux hE v hv hgv,
    b4c_deg_canonical_aux hE' w hw hgw] at hsum
  exact hsum



end HodgeLean.Foundations.Program
