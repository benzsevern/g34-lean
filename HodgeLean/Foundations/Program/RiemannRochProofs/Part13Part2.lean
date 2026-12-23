module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part13Part1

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

/-- Regular parameter germs on the family image give a graph differential without a pole. -/
lemma RiemannRochEichler_graph_nonneg_of_image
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
    (p : C) (himage : ∀ y, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F y).1 p) 0)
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
    exact add_nonneg (RiemannRochEichler_modified_graph_nonneg_of_image hE S hS W
      hw ha hz K G (fun r ↦ η ⟨r, b4cov_lineEquiv hE 1⟩)
      F hF (f p) p himage hGe hK T hTa hT0) hTa.deriv.meromorphicOrderAt_nonneg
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


/-- The normalized graph differential also has no pole at its reference parameter. -/
lemma RiemannRochEichler_normalized_graph_nonneg_off_auxiliary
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
    (p : C) (hp : p ∉ Set.range a)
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
  have himage : ∀ y, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F' y).1 p) 0 := by
    intro y
    by_cases hy : y ∈ S
    · simp only [F', if_pos hy]
      change 0 ≤ meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) 0
      rw [meromorphicOrderAt_const, if_pos rfl]
      exact le_top
    · simp only [F', if_neg hy]
      have ho := RiemannRochEichler_modified_parameter_orders hE a ha b hb q y hq
        (hFA y hy) (hFq y hy) K hnorm G (hGout y hy) N hGo p
      rw [meromorphicOrderAt_congr (hrep y hy p)]
      rw [show (fun t ↦ residue (fun z ↦ HurwitzPrymRR_loc hE
          (K ((extChartAt 𝓘(ℂ, E) p).symm
            (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE t))) y z / z) 0 *
          (RiemannRochEichler_functionLocal hE G p t - (G y).elim 0 id) *
            HurwitzPrymRR_loc hE η p t) = _ * HurwitzPrymRR_loc hE η p from rfl,
        meromorphicOrderAt_mul ho.1 (η.property.2 p)]
      exact add_nonneg (ho.2.2 hp hGpfin) hηa.meromorphicOrderAt_nonneg
  apply RiemannRochEichler_graph_nonneg_of_image hE (S : Set C) S.finite_toSet W
    (fun w ↦ (hW w.1 w.property).1) (fun w ↦ (hW w.1 w.property).2.1)
    (fun w ↦ (hW w.1 w.property).2.2) K G η F' hF' f hf f.injective p himage hηa hη0
    hGpfin (by rw [hGe]; exact OnePoint.coe_ne_infty _)
    (by rw [hGp, hGe]; exact zero_ne_one)
  intro r hr hre
  exact (hK r (hFA r hr) (hFq r hr)).2.2.2.1 (f p) hre.symm hfq


/-- A finite family of auxiliary point contributions separates from a finitely supported residue sum. -/
lemma RiemannRochEichler_residue_sum_algebra
    {X ι : Type*} [Fintype ι] (u : X → ℂ) (hu : Function.HasFiniteSupport u)
    (a : ι → X) (c : ι → ℂ) (q : X) :
    (∑ᶠ x, (u x + (if x = q then 1 else 0) - ∑ i, if x = a i then c i else 0)) =
      (∑ᶠ x, u x) + 1 - ∑ i, c i := by
  classical
  let v := fun x : X ↦ if x = q then (1 : ℂ) else 0
  let w := fun i x ↦ if x = a i then c i else 0
  have hv : Function.HasFiniteSupport v := (Set.finite_singleton q).subset (by
    intro x hx
    by_contra h
    exact hx (if_neg h))
  have hw (i : ι) : Function.HasFiniteSupport (w i) := (Set.finite_singleton (a i)).subset (by
    intro x hx
    by_contra h
    exact hx (if_neg h))
  have hsum : Function.HasFiniteSupport (fun x ↦ ∑ i, w i x) := (Set.finite_range a).subset (by
    intro x hx
    by_contra h
    apply hx
    apply Finset.sum_eq_zero
    intro i hi
    exact if_neg (fun he ↦ h ⟨i, he.symm⟩))
  have hvr : ∑ᶠ x, v x = 1 := by
    rw [finsum_eq_single v q (fun x hx ↦ if_neg hx)]
    exact if_pos rfl
  have hwr (i : ι) : ∑ᶠ x, w i x = c i := by
    rw [finsum_eq_single (w i) (a i) (fun x hx ↦ if_neg hx)]
    exact if_pos rfl
  change (∑ᶠ x, (u x + v x - ∑ i, w i x)) = _
  rw [finsum_sub_distrib (f := fun x ↦ u x + v x) (g := fun x ↦ ∑ i, w i x) (hu.add hv) hsum, finsum_add_distrib hu hv, hvr,
    finsum_sum_comm Finset.univ (fun x i ↦ w i x) (fun i hi ↦ hw i)]
  simp only [hwr]


/-- RiemannRochTop: scalar endomorphisms commute with a change of tangent coordinates. -/
theorem b4c_eichler_trace_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (s : C ≃ₜ C) (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s)
    (hne : s ≠ Homeomorph.refl C) (n : ℕ) (hn : 0 < n) (hord : s^[n] = id) :
    LinearMap.trace ℂ (b3_HolForm E C) (b4c_formPullbackEnd s hs) =
      1 + ∑ᶠ p : C, if s p = p then b4c_rotation hE s p / (1 - b4c_rotation hE s p) else 0 := by
  classical
  have hne' : (s : C → C) ≠ id := by
    intro h
    apply hne
    ext x
    exact congrFun h x
  let P := {x : C | s x = x}
  have hP : P.Finite := RiemannRochTop_fixed_finite hE s hs hne'
  obtain ⟨ι, a, b, hι, ha, haP, hb⟩ := RiemannRochEichler_normalized_basis_away hE P hP
  letI : Finite ι := hι
  letI : Fintype ι := Fintype.ofFinite ι
  let B := (P ∪ Set.range a) ∪ s '' Set.range a
  have hB : B.Finite := (hP.union (Set.finite_range a)).union ((Set.finite_range a).image s)
  obtain ⟨z, hz⟩ := (RiemannRochEichler_coordinate_avoid_finite hE B hB (Classical.arbitrary C)).exists
  let q := (extChartAt 𝓘(ℂ, E) (Classical.arbitrary C)).symm
    (extChartAt 𝓘(ℂ, E) (Classical.arbitrary C) (Classical.arbitrary C) + b4cov_lineEquiv hE z)
  have hqP : s q ≠ q := fun h ↦ hz (Or.inl (Or.inl h))
  have hq : q ∉ Set.range a := fun h ↦ hz (Or.inl (Or.inr h))
  have hqa : ∀ i, s (a i) ≠ q := fun i h ↦ hz (Or.inr ⟨a i, ⟨i, rfl⟩, h⟩)
  let r := s.symm q
  have hsr : s r = q := s.apply_symm_apply q
  have hrA : r ∉ Set.range a := by
    rintro ⟨i, hi⟩
    exact hqa i ((congrArg s hi).trans hsr)
  have hrq : r ≠ q := fun h ↦ hqP ((congrArg s h).symm.trans hsr)
  have hrP : s r ≠ r := fun h ↦ hrq (h.symm.trans hsr)
  obtain ⟨K, hK, _⟩ := RiemannRochEichler_regular_kernel_family hE a ha b hb q hq
  let θ : b4c_MeroForm E C hE := ⟨fun t : TangentBundle 𝓘(ℂ, E) C ↦ K t.1
    ⟨s t.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) s t.1 t.2⟩,
    RiemannRochEichler_normalized_graph_meromorphic hE a ha b hb q hq K hK s hs hne⟩
  let u := fun x : C ↦ if s x = x then b4c_rotation hE s x / (1 - b4c_rotation hE s x) else 0
  let c := fun i ↦ RiemannRochEichler_eval hE (a i) (b4c_formPullbackEnd s hs (b i))
  have hu : Function.HasFiniteSupport u := hP.subset (by
    intro x hx
    by_contra h
    exact hx (if_neg h))
  have htrace : LinearMap.trace ℂ (b3_HolForm E C) (b4c_formPullbackEnd s hs) = ∑ i, c i := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b]
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [c, Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using
      LinearMap.congr_fun (RiemannRochEichler_normalized_coord hE a b hb i)
        (b4c_formPullbackEnd s hs (b i))
  have hres (x : C) : b4c_res (hE := hE) θ x =
      u x + (if x = r then 1 else 0) - ∑ i, if x = a i then c i else 0 := by
    by_cases hxA : x ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hxA
      have hai : s (a i) ≠ a i := haP i
      have hair : a i ≠ r := fun h ↦ hrA ⟨i, h⟩
      have hr := RiemannRochEichler_normalized_graph_auxiliary_residue hE a ha b hb q hq
        K hK s hs i hai (hqa i)
      have hc := RiemannRochEichler_pullback_evaluation hE s hs (b i) (a i)
      have hr' : b4c_res (hE := hE) θ (a i) = -c i := by
        change residue (HurwitzPrymRR_loc hE θ (a i)) 0 = -c i
        rw [hr]
        change _ = -RiemannRochEichler_eval hE (a i) (b4c_formPullbackEnd s hs (b i))
        rw [hc, neg_mul]
      simpa only [u, if_neg hai, if_neg hair, ha.eq_iff, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, zero_add, zero_sub] using hr'
    · have hsum : (∑ i, if x = a i then c i else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact if_neg (fun h ↦ hxA ⟨i, h.symm⟩)
      rw [hsum, sub_zero]
      by_cases hfix : s x = x
      · have hxq : x ≠ q := fun h ↦ hqP (h ▸ hfix)
        have hxr : x ≠ r := fun h ↦ hrP (h ▸ hfix)
        have hrot := (RiemannRochEichler_normalized_graph_rotation_residue hE a ha b hb q hq
          K hK s hs hne n hn hord x hfix hxA hxq).2
        change b4c_res (hE := hE) θ x = _ at hrot
        simpa only [u, if_pos hfix, if_neg hxr, add_zero] using hrot
      · by_cases hxref : s x = q
        · have hxr : x = r := s.injective (hxref.trans hsr.symm)
          subst x
          have hr := RiemannRochEichler_normalized_graph_reference_residue hE a ha b hb q hq
            K hK s hs r hrA hrq hsr
          change b4c_res (hE := hE) θ r = 1 at hr
          simpa only [u, if_neg hrP, if_pos rfl, if_true, zero_add] using hr
        · have hxr : x ≠ r := fun h ↦ hxref ((congrArg s h).trans hsr)
          have hz := residue_eq_zero_of_meromorphicOrderAt_nonneg
            (RiemannRochEichler_normalized_graph_nonneg_off_auxiliary hE a ha b hb q hq
              K hK s hs x hxA hfix hxref)
          change b4c_res (hE := hE) θ x = 0 at hz
          simpa only [u, if_neg hfix, if_neg hxr, zero_add] using hz
  have hsum := finsum_congr hres
  rw [b4c_residue_sum_aux hE θ, RiemannRochEichler_residue_sum_algebra u hu a c r] at hsum
  rw [htrace]
  change (∑ i, c i) = 1 + ∑ᶠ x, u x
  linear_combination hsum

lemma RiemannRochEichler_chart_residue [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (s : C ≃ₜ C)
    (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω s) (hne : s ≠ Homeomorph.refl C)
    (n : ℕ) (hn : 0 < n) (hord : s^[n] = id) (p : C) (hp : s p = p) :
    let T := b4cov_transport hE hE (b4cov_expr E E s p p)
      (extChartAt 𝓘(ℂ, E) p p)
    residue (fun z ↦ deriv T z / (z - T z)) 0 =
      b4c_rotation hE s p / (1 - b4c_rotation hE s p) := by
  have hsrc : s ((extChartAt 𝓘(ℂ, E) p).symm (extChartAt 𝓘(ℂ, E) p p)) ∈
      (extChartAt 𝓘(ℂ, E) p).source := by
    rw [extChartAt_to_inv, hp]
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
      Function.comp_id] using (b4c_rotation_chart_independent_aux hE s hs p hp
      (chartAt E p) (chart_mem_atlas E p) (mem_chart_source E p)).symm
  have hDne : deriv (b4cov_transport hE hE (b4cov_expr E E s p p)
      (extChartAt 𝓘(ℂ, E) p p)) 0 ≠ 1 := by
    rw [hD]
    exact RiemannRochTop_rotation_ne_one hE s hs hne n hn hord p hp
  dsimp only
  have hT : AnalyticAt ℂ (b4cov_transport hE hE (b4cov_expr E E s p p)
      (extChartAt 𝓘(ℂ, E) p p)) 0 := b4cov_transport_analyticAt hE hE hA
  simpa only [hD] using RiemannRochTop_local_trace_residue _ 0 hT
    (b4cov_transport_zero hE hE _ _) hDne

/-- A residue-dual family reads the diagonal coefficients of an endomorphism. -/
lemma RiemannRochEichler_residue_dual_trace {V ι : Type*} [AddCommGroup V]
    [Module ℂ V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ V)
    (a : ι → V →ₗ[ℂ] (ℂ → ℂ)) (z : ι → ℂ)
    (ha : ∀ i v, MeromorphicAt (a i v) (z i))
    (hdual : ∀ i j, residue (a i (b j)) (z i) = if i = j then 1 else 0)
    (A : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V A = ∑ i, residue (a i (A (b i))) (z i) := by
  have hcoord (i : ι) : RiemannRochEichler_residueLinearMap (a i) (z i) (ha i) =
      b.coord i := by
    apply b.ext
    intro j
    change residue (a i (b j)) (z i) = b.repr (b j) i
    rw [hdual, Module.Basis.repr_self]
    simp only [Finsupp.single_apply, eq_comm]
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply,
    RiemannRochEichler_residueLinearMap, LinearMap.coe_mk, AddHom.coe_mk] using
    (LinearMap.congr_fun (hcoord i) (A (b i))).symm

/-- The Cauchy principal part represents evaluation of a holomorphic form. -/
lemma RiemannRochEichler_eval_residue (hE : Module.finrank ℂ E = 1)
    (w : b3_HolForm E C) (p : C) :
    residue (fun z ↦ HurwitzPrymRR_loc hE w p z / z) 0 =
      RiemannRochEichler_eval hE p w := by
  have h := residue_div_sub_pow_of_analyticAt (RiemannRochEichler_loc_analytic hE w p) 0
  have hres : residue (fun z ↦ HurwitzPrymRR_loc hE w p z / z) 0 =
      HurwitzPrymRR_loc hE w p 0 := by
    simpa only [sub_zero, zero_add, pow_one, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] using h
  rw [hres]
  change w.1 ⟨(extChartAt 𝓘(ℂ, E) p).symm
    (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE 0), _⟩ = _
  rw [map_zero, add_zero, extChartAt_to_inv, b4cov_vec_self]
  rfl

/-- Evaluations on tangent generators span the dual of the holomorphic forms. -/
lemma RiemannRochEichler_eval_span [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) :
    Submodule.span ℂ (Set.range (RiemannRochEichler_eval (C := C) hE)) = ⊤ := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  have : Module.Finite ℂ (b3_HolForm E C) := b3Forms_holForm_finiteDimensional hE
  apply Submodule.span_eq_top_of_ne_zero
  intro w hw
  by_contra h
  push Not at h
  apply hw
  apply Subtype.ext
  funext v
  have hp : w.1 ⟨v.1, b4cov_lineEquiv hE 1⟩ = 0 :=
    h (RiemannRochEichler_eval hE v.1) ⟨v.1, rfl⟩
  have hv : v.2 = (b4cov_lineEquiv hE).symm v.2 • b4cov_lineEquiv hE 1 := by
    change (v.2 : E) = (b4cov_lineEquiv hE).symm (v.2 : E) • b4cov_lineEquiv hE 1
    rw [← map_smul, smul_eq_mul, mul_one]
    exact ((b4cov_lineEquiv hE).apply_symm_apply (v.2 : E)).symm
  change w.1 ⟨v.1, v.2⟩ = 0
  calc
    w.1 ⟨v.1, v.2⟩ = w.1 ⟨v.1, (b4cov_lineEquiv hE).symm v.2 •
        b4cov_lineEquiv hE 1⟩ := congrArg (fun u : E ↦ w.1 ⟨v.1, u⟩) hv
    _ = (b4cov_lineEquiv hE).symm v.2 * w.1 ⟨v.1, b4cov_lineEquiv hE 1⟩ :=
      HurwitzPrymRR_IsLinear.smul w.property.2 _ _ _
    _ = 0 := mul_eq_zero_of_right _ hp

/-- Every functional on holomorphic forms is a finite sum of Cauchy residue pairings. -/
lemma RiemannRochEichler_dual_residues [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (l : Module.Dual ℂ (b3_HolForm E C)) :
    ∃ c : C →₀ ℂ, ∀ w : b3_HolForm E C,
      l w = c.sum (fun p a ↦ residue (fun z ↦ a * (HurwitzPrymRR_loc hE w p z / z)) 0) := by
  classical
  have hl : l ∈ Submodule.span ℂ (Set.range (RiemannRochEichler_eval (C := C) hE)) := by
    rw [RiemannRochEichler_eval_span hE]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hl
  refine ⟨c, fun w ↦ ?_⟩
  have h := LinearMap.congr_fun hc w
  simpa only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    residue_const_mul, RiemannRochEichler_eval_residue] using h.symm

/-- A basis has finite residue-dual principal parts, which recover every endomorphism trace. -/
lemma RiemannRochEichler_exists_residue_dual [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ (b3_HolForm E C)) :
    ∃ c : ι → C →₀ ℂ,
      (∀ i w, b.repr w i = (c i).sum (fun p a ↦
        residue (fun z ↦ a * (HurwitzPrymRR_loc hE w p z / z)) 0)) ∧
      ∀ A : Module.End ℂ (b3_HolForm E C),
        LinearMap.trace ℂ (b3_HolForm E C) A = ∑ i, (c i).sum (fun p a ↦
          residue (fun z ↦ a * (HurwitzPrymRR_loc hE (A (b i)) p z / z)) 0) := by
  classical
  choose c hc using fun i ↦ RiemannRochEichler_dual_residues hE (b.coord i)
  refine ⟨c, hc, fun A ↦ ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using
    hc i (A (b i))

/-- Auxiliary Cauchy principal parts may avoid any prescribed finite set. -/
lemma RiemannRochEichler_dual_residues_away [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (F : Set C) (hF : F.Finite)
    (l : Module.Dual ℂ (b3_HolForm E C)) :
    ∃ c : {p : C // p ∉ F} →₀ ℂ, ∀ w : b3_HolForm E C,
      l w = c.sum (fun p a ↦ residue
        (fun z ↦ a * (HurwitzPrymRR_loc hE w p.1 z / z)) 0) := by
  classical
  have : ∀ p : C, NeBot (𝓝[≠] p) := RiemannRochEichler_nhdsNE_neBot hE
  have hd : Dense Fᶜ := by simpa only [← Set.compl_eq_univ_sdiff] using dense_univ.sdiff_finite hF
  have hl : l ∈ Submodule.span ℂ
      (Set.range (fun p : (Fᶜ : Set C) ↦ RiemannRochEichler_eval hE p.1)) := by
    rw [RiemannRochEichler_eval_span_dense hE Fᶜ hd]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hl
  refine ⟨c, fun w ↦ ?_⟩
  have h := LinearMap.congr_fun hc w
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    residue_const_mul, RiemannRochEichler_eval_residue] at h ⊢
  exact h.symm

/-- A residue-dual basis and its trace formula can avoid a finite set of points. -/
lemma RiemannRochEichler_exists_residue_dual_away
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (F : Set C) (hF : F.Finite)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ (b3_HolForm E C)) :
    ∃ c : ι → {p : C // p ∉ F} →₀ ℂ,
      (∀ i w, b.repr w i = (c i).sum (fun p a ↦
        residue (fun z ↦ a * (HurwitzPrymRR_loc hE w p.1 z / z)) 0)) ∧
      ∀ A : Module.End ℂ (b3_HolForm E C),
        LinearMap.trace ℂ (b3_HolForm E C) A = ∑ i, (c i).sum (fun p a ↦
          residue (fun z ↦ a * (HurwitzPrymRR_loc hE (A (b i)) p.1 z / z)) 0) := by
  classical
  choose c hc using fun i ↦ RiemannRochEichler_dual_residues_away hE F hF (b.coord i)
  refine ⟨c, hc, fun A ↦ ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using
    hc i (A (b i))

/-- A normalized basis expresses the trace as Cauchy residues at distinct auxiliary points. -/
lemma RiemannRochEichler_trace_auxiliary_residues (hE : Module.finrank ℂ E = 1)
    {ι : Type} [Fintype ι] (p : ι → C) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (p i) (b j) = if i = j then 1 else 0)
    (A : Module.End ℂ (b3_HolForm E C)) :
    LinearMap.trace ℂ (b3_HolForm E C) A =
      ∑ i, residue (fun z ↦ HurwitzPrymRR_loc hE (A (b i)) (p i) z / z) 0 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [RiemannRochEichler_eval_residue]
  simpa only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using
    LinearMap.congr_fun (RiemannRochEichler_normalized_coord hE p b hb i) (A (b i))


/-- Simple-pole differentials with identical residues differ by a holomorphic differential in germs. -/
lemma RiemannRochEichler_same_residues_holomorphic_difference [T1Space C] [CompactSpace C]
    (hE : Module.finrank ℂ E = 1) (w₁ w₂ : b4c_MeroForm E C hE)
    (h₁ : ∀ p, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ p) 0)
    (h₂ : ∀ p, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ p) 0)
    (hr : ∀ p, b4c_res (hE := hE) w₁ p = b4c_res (hE := hE) w₂ p) :
    ∃ v : b3_HolForm E C, ∀ p,
      HurwitzPrymRR_loc hE v p =ᶠ[𝓝[≠] 0]
        fun z ↦ HurwitzPrymRR_loc hE w₁ p z - HurwitzPrymRR_loc hE w₂ p z := by
  have hm : b4c_IsMeroForm hE (fun t ↦ w₁ t - w₂ t) := by
    refine ⟨?_, fun p ↦ (w₁.property.2 p).sub (w₂.property.2 p)⟩
    intro p a u v
    change w₁ ⟨p, a • u + v⟩ - w₂ ⟨p, a • u + v⟩ = _
    rw [w₁.property.1 p a u v, w₂.property.1 p a u v]
    ring
  let w : b4c_MeroForm E C hE := ⟨fun t ↦ w₁ t - w₂ t, hm⟩
  apply RiemannRochEichler_regularize_no_poles hE w
  intro p
  apply (w.property.2 p).meromorphicOrderAt_nonneg_iff.mpr
  obtain ⟨g₁, hg₁, he₁⟩ := RiemannRochEichler_simple_pole_split (w₁.property.2 p) (h₁ p)
  obtain ⟨g₂, hg₂, he₂⟩ := RiemannRochEichler_simple_pole_split (w₂.property.2 p) (h₂ p)
  refine ⟨g₁ - g₂, hg₁.sub hg₂, ?_⟩
  have hp : residue (HurwitzPrymRR_loc hE w₁ p) 0 =
      residue (HurwitzPrymRR_loc hE w₂ p) 0 := hr p
  filter_upwards [he₁, he₂] with z hz₁ hz₂
  change HurwitzPrymRR_loc hE w₁ p z - HurwitzPrymRR_loc hE w₂ p z = g₁ z - g₂ z
  rw [hz₁, hz₂, hp]
  ring


/-- Equal residues and regular normalized values determine simple-pole differential germs uniquely. -/
lemma RiemannRochEichler_normalized_simple_pole_unique [T1Space C] [CompactSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type}
    (p : ι → C) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (p i) (b j) = if i = j then 1 else 0)
    (w₁ w₂ : b4c_MeroForm E C hE)
    (h₁ : ∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0)
    (h₂ : ∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0)
    (hr : ∀ x, b4c_res (hE := hE) w₁ x = b4c_res (hE := hE) w₂ x)
    (ha₁ : ∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE w₁ (p i)) 0)
    (ha₂ : ∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE w₂ (p i)) 0)
    (hv : ∀ i, w₁ ⟨p i, b4cov_lineEquiv hE 1⟩ = w₂ ⟨p i, b4cov_lineEquiv hE 1⟩) :
    ∀ x, HurwitzPrymRR_loc hE w₁ x =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE w₂ x := by
  obtain ⟨v, he⟩ := RiemannRochEichler_same_residues_holomorphic_difference hE w₁ w₂ h₁ h₂ hr
  have hzero (θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (x : C) :
      HurwitzPrymRR_loc hE θ x 0 = θ ⟨x, b4cov_lineEquiv hE 1⟩ := by
    change θ ⟨(extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE 0), _⟩ = _
    rw [map_zero, add_zero, extChartAt_to_inv, b4cov_vec_self]
  have hveval (i : ι) : RiemannRochEichler_eval hE (p i) v = 0 := by
    have hc := (RiemannRochEichler_loc_analytic hE v (p i)).continuousAt
    have h := (hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((ha₁ i).sub (ha₂ i)).continuousAt).mp (he (p i)) |>.self_of_nhds
    change HurwitzPrymRR_loc hE v (p i) 0 =
      HurwitzPrymRR_loc hE w₁ (p i) 0 - HurwitzPrymRR_loc hE w₂ (p i) 0 at h
    rw [hzero, hzero, hzero, hv i, sub_self] at h
    exact h
  have hv0 : v = 0 := by
    apply b.ext_elem
    intro i
    change b.coord i v = b.coord i 0
    rw [RiemannRochEichler_normalized_coord hE p b hb i, hveval, map_zero]
  intro x
  have hx := he x
  rw [hv0] at hx
  filter_upwards [hx] with z hz
  change 0 = HurwitzPrymRR_loc hE w₁ x z - HurwitzPrymRR_loc hE w₂ x z at hz
  exact sub_eq_zero.mp hz.symm


/-- Normalized third-kind differentials form a family with meromorphic coefficients in the pole parameter. -/
lemma RiemannRochEichler_normalized_kernel_family
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (ha : Function.Injective a) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (q : C) (hq : q ∉ Set.range a) :
    ∃ K : C → b4c_MeroForm E C hE,
      (∀ p, p ∉ Set.range a → p ≠ q →
        b4c_res (hE := hE) (K p) p = -1 ∧ b4c_res (hE := hE) (K p) q = 1 ∧
        (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
        (∀ x, x ≠ p → x ≠ q → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
        (∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE (K p) (a i)) 0) ∧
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
      (∀ x, x ≠ p → x ≠ q → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0) ∧
      (∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE w (a i)) 0) ∧
      ∀ i, w ⟨a i, b4cov_lineEquiv hE 1⟩ = 0 := by
    by_cases hp : p ∉ Set.range a
    · by_cases hpq : p ≠ q
      · obtain ⟨w, hw⟩ := RiemannRochEichler_normalized_third_kind hE a b hb p q hpq
          (fun i h ↦ hp ⟨i, h⟩) (fun i h ↦ hq ⟨i, h⟩)
        exact ⟨w, fun _ _ ↦ hw⟩
      · exact ⟨w₀, fun _ h ↦ (hpq h).elim⟩
    · exact ⟨w₀, fun h _ ↦ (hp h).elim⟩
  choose K hK using hex
  refine ⟨K, hK, ?_⟩
  intro y hy hyq r
  exact RiemannRochEichler_normalized_parameter_meromorphic hE a ha b hb q y hq hy hyq K hK r


/-- Analytic centred coefficients are analytic at the corresponding point in any overlapping chart. -/
lemma RiemannRochEichler_chart_analytic_of_loc (hE : Module.finrank ℂ E = 1)
    (w : TangentBundle 𝓘(ℂ, E) C → ℂ) (hw : HurwitzPrymRR_IsLinear w)
    (p q : C) (hq : q ∈ (extChartAt 𝓘(ℂ, E) p).source)
    (ha : AnalyticAt ℂ (HurwitzPrymRR_loc hE w q) 0) :
    AnalyticAt ℂ (HurwitzPrymRR_loc hE w p)
      ((b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) p q - extChartAt 𝓘(ℂ, E) p p)) := by
  have hid : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (id : C → C) := contMDiff_id
  have he := HurwitzPrymRR_loc_pullback hE hE id hid q p hq w hw
  rw [HurwitzPrymRR_pullback_id] at he
  let G := b4cov_expr E E (id : C → C) q p
  let T := b4cov_transport hE hE G (extChartAt 𝓘(ℂ, E) q q)
  let c := (b4cov_lineEquiv hE).symm
    (extChartAt 𝓘(ℂ, E) p q - extChartAt 𝓘(ℂ, E) p p)
  obtain ⟨hT, hT'⟩ := RiemannRochEichler_chart_transition_unit hE p q hq
  change AnalyticAt ℂ T 0 at hT
  change deriv T 0 ≠ 0 at hT'
  have hquot : AnalyticAt ℂ (fun z ↦ HurwitzPrymRR_loc hE w q z / deriv T z) 0 :=
    ha.div hT.deriv hT'
  have hcomp : AnalyticAt ℂ (fun z ↦ HurwitzPrymRR_loc hE w p (c + T z)) 0 := by
    apply hquot.congr
    filter_upwards [he, hT.deriv.continuousAt.eventually_ne hT'] with z hz hn
    change HurwitzPrymRR_loc hE w q z / deriv T z = _
    change HurwitzPrymRR_loc hE w q z = HurwitzPrymRR_loc hE w p (c + T z) * deriv T z at hz
    rw [hz, mul_div_cancel_right₀ _ hn]
  have hA : AnalyticAt ℂ (fun z ↦ c + T z) 0 := analyticAt_const.add hT
  have hA' : deriv (fun z ↦ c + T z) 0 ≠ 0 := by
    simpa only [deriv_const_add] using hT'
  have h := (analyticAt_comp_iff_of_deriv_ne_zero (g := HurwitzPrymRR_loc hE w p) hA hA').mp hcomp
  simpa only [T, b4cov_transport_zero, add_zero] using h


/-- In a finite-dimensional function space, pointwise analytic dependence is analytic under every functional. -/
lemma RiemannRochEichler_analytic_dual_of_pointwise {X : Type*}
    (V : Submodule ℂ (X → ℂ)) [Module.Finite ℂ V]
    (F : ℂ → V) (x : ℂ) (hF : ∀ y, AnalyticAt ℂ (fun t ↦ (F t).1 y) x)
    (l : Module.Dual ℂ V) : AnalyticAt ℂ (fun t ↦ l (F t)) x := by
  let ev : X → Module.Dual ℂ V := fun y ↦ (LinearMap.proj y).comp V.subtype
  have hs : Submodule.span ℂ (Set.range ev) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    by_contra h
    push Not at h
    apply hv
    apply Subtype.ext
    funext y
    exact h (ev y) ⟨y, rfl⟩
  have hl : l ∈ Submodule.span ℂ (Set.range ev) := by rw [hs]; exact Submodule.mem_top
  induction hl using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨y, rfl⟩ := hl
    exact hF y
  | zero => exact analyticAt_const
  | add l m _ _ hl hm => exact hl.add hm
  | smul c l _ hl => exact hl.const_smul


/-- Separate analytic dependence in a fixed finite-dimensional function space is jointly analytic. -/
lemma RiemannRochEichler_joint_analytic_of_finite_dimensional
    (V : Submodule ℂ (ℂ → ℂ)) [Module.Finite ℂ V]
    (F : ℂ → V) (x y : ℂ)
    (hx : ∀ z, AnalyticAt ℂ (fun t ↦ (F t).1 z) x)
    (hy : ∀ v : V, AnalyticAt ℂ v.1 y) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (F z.1).1 z.2) (x, y) := by
  classical
  let b := Module.finBasis ℂ V
  have hc (i : Fin (Module.finrank ℂ V)) : AnalyticAt ℂ (fun t ↦ b.coord i (F t)) x :=
    RiemannRochEichler_analytic_dual_of_pointwise V F x hx (b.coord i)
  have he (t u : ℂ) : (F t).1 u = ∑ i, b.coord i (F t) * (b i).1 u := by
    have h := congrArg (fun v : V ↦ v.1 u) (b.sum_repr (F t))
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, Module.Basis.coord_apply] using h.symm
  have hsum : AnalyticAt ℂ
      (fun z : ℂ × ℂ ↦ ∑ i, b.coord i (F z.1) * (b i).1 z.2) (x, y) := by
    apply Finset.analyticAt_fun_sum
    intro i hi
    have h₁ : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ b.coord i (F z.1)) (x, y) :=
      AnalyticAt.comp (g := fun t ↦ b.coord i (F t)) (f := Prod.fst) (hc i) analyticAt_fst
    have h₂ : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (b i).1 z.2) (x, y) :=
      AnalyticAt.comp (g := (b i).1) (f := Prod.snd) (hy (b i)) analyticAt_snd
    exact h₁.mul h₂
  simpa only [← he] using hsum


/-- The coefficients of a regular normalized family in a fixed chart are meromorphic in the pole parameter. -/
lemma RiemannRochEichler_fixed_chart_parameter_meromorphic
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (ha : Function.Injective a) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (q y e : C) (hq : q ∉ Set.range a) (hy : y ∉ Set.range a) (hyq : y ≠ q)
    (hye : y ∈ (extChartAt 𝓘(ℂ, E) e).source)
    (K : C → b4c_MeroForm E C hE)
    (hK : ∀ p, p ∉ Set.range a → p ≠ q →
      b4c_res (hE := hE) (K p) p = -1 ∧ b4c_res (hE := hE) (K p) q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → AnalyticAt ℂ (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0) (r : C) :
    MeromorphicAt (fun t ↦ HurwitzPrymRR_loc hE
      (K ((extChartAt 𝓘(ℂ, E) r).symm
        (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) e
      ((b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) e y - extChartAt 𝓘(ℂ, E) e e))) 0 := by
  have hm := RiemannRochEichler_normalized_parameter_meromorphic hE a ha b hb q y hq hy hyq K
    (by
      intro p hp hpq
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hK p hp hpq
      exact ⟨h₁, h₂, h₃, fun x hxp hxq ↦ (h₄ x hxp hxq).meromorphicOrderAt_nonneg,
        fun i ↦ h₄ (a i) (fun h ↦ hp ⟨i, h⟩) (fun h ↦ hq ⟨i, h⟩), h₅⟩) r
  let T := b4cov_transport hE hE (b4cov_expr E E (id : C → C) y e)
    (extChartAt 𝓘(ℂ, E) y y)
  have hd : deriv T 0 ≠ 0 := (RiemannRochEichler_chart_transition_unit hE e y hye).2
  let c := (b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) e y - extChartAt 𝓘(ℂ, E) e e)
  let S := Set.range a ∪ ({q, y} : Set C)
  have hS : S.Finite := (Set.finite_range a).union (Set.toFinite _)
  have he : ∀ p ∉ S, HurwitzPrymRR_loc hE (K p) e c =
      residue (fun z ↦ HurwitzPrymRR_loc hE (K p) y z / z) 0 / deriv T 0 := by
    intro p hp
    have hpA : p ∉ Set.range a := fun h ↦ hp (Or.inl h)
    have hpq : p ≠ q := fun h ↦ hp (Or.inr (Or.inl h))
    have hpy : p ≠ y := fun h ↦ hp (Or.inr (Or.inr h))
    have han := (hK p hpA hpq).2.2.2.1 y (Ne.symm hpy) hyq
    rw [RiemannRochEichler_residue_germ_value han Filter.EventuallyEq.rfl]
    apply (eq_div_iff hd).mpr
    exact (RiemannRochEichler_chart_value hE (K p) (K p).property.1 e y hye).symm
  have hloc := RiemannRochEichler_scalar_loc_congr_off_finite hE S hS _ _ he r
  exact (hm.div (MeromorphicAt.const (deriv T 0) 0)).congr hloc.symm


/-- Fixed-chart coefficients of a regular normalized family are analytic away from the parameter exceptions. -/
lemma RiemannRochEichler_fixed_chart_parameter_analytic
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (ha : Function.Injective a) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (q y e : C) (hq : q ∉ Set.range a) (hy : y ∉ Set.range a) (hyq : y ≠ q)
    (hye : y ∈ (extChartAt 𝓘(ℂ, E) e).source)
    (K : C → b4c_MeroForm E C hE)
    (hK : ∀ p, p ∉ Set.range a → p ≠ q →
      b4c_res (hE := hE) (K p) p = -1 ∧ b4c_res (hE := hE) (K p) q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → AnalyticAt ℂ (HurwitzPrymRR_loc hE (K p) x) 0) ∧
      ∀ i, K p ⟨a i, b4cov_lineEquiv hE 1⟩ = 0) (r : C) (hr : r ∉ Set.range a) (hrq : r ≠ q) (hry : r ≠ y) :
    AnalyticAt ℂ (fun t ↦ HurwitzPrymRR_loc hE
      (K ((extChartAt 𝓘(ℂ, E) r).symm
        (extChartAt 𝓘(ℂ, E) r r + b4cov_lineEquiv hE t))) e
      ((b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) e y - extChartAt 𝓘(ℂ, E) e e))) 0 := by
  have hm := RiemannRochEichler_normalized_parameter_analytic hE a ha b hb q y hq hy hyq K
    (by
      intro p hp hpq
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hK p hp hpq
      exact ⟨h₁, h₂, h₃, fun x hxp hxq ↦ (h₄ x hxp hxq).meromorphicOrderAt_nonneg,
        fun i ↦ h₄ (a i) (fun h ↦ hp ⟨i, h⟩) (fun h ↦ hq ⟨i, h⟩), h₅⟩) r hr hrq hry
  let T := b4cov_transport hE hE (b4cov_expr E E (id : C → C) y e)
    (extChartAt 𝓘(ℂ, E) y y)
  have hd : deriv T 0 ≠ 0 := (RiemannRochEichler_chart_transition_unit hE e y hye).2
  let c := (b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) e y - extChartAt 𝓘(ℂ, E) e e)
  let S := Set.range a ∪ ({q, y} : Set C)
  have hS : S.Finite := (Set.finite_range a).union (Set.toFinite _)
  have he : ∀ p ∉ S, HurwitzPrymRR_loc hE (K p) e c =
      residue (fun z ↦ HurwitzPrymRR_loc hE (K p) y z / z) 0 / deriv T 0 := by
    intro p hp
    have hpA : p ∉ Set.range a := fun h ↦ hp (Or.inl h)
    have hpq : p ≠ q := fun h ↦ hp (Or.inr (Or.inl h))
    have hpy : p ≠ y := fun h ↦ hp (Or.inr (Or.inr h))
    have han := (hK p hpA hpq).2.2.2.1 y (Ne.symm hpy) hyq
    rw [RiemannRochEichler_residue_germ_value han Filter.EventuallyEq.rfl]
    apply (eq_div_iff hd).mpr
    exact (RiemannRochEichler_chart_value hE (K p) (K p).property.1 e y hye).symm
  have hloc := RiemannRochEichler_scalar_loc_congr_off_finite hE S hS _ _ he r
  apply (hm.div analyticAt_const hd).congr
  apply (eventuallyEq_nhds_of_eventuallyEq_nhdsNE hloc _).symm
  simp only [map_zero, add_zero, extChartAt_to_inv]
  exact he r (by simpa only [S, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] using And.intro hr (And.intro hrq hry))


/-- Cancelling the diagonal pole with a difference of analytic values gives the derivative at the diagonal. -/
lemma RiemannRochEichler_diagonal_regular_value {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (ho : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f 0)
    (hr : residue f 0 = -1) (hg : AnalyticAt ℂ g 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      (fun z ↦ f z * (g 0 - g z)) =ᶠ[𝓝[≠] 0] h ∧ h 0 = deriv g 0 := by
  obtain ⟨h, ha, he, hv⟩ := RiemannRochEichler_cancel_simple_pole hf ho
    (analyticAt_const.sub hg) (sub_self (g 0))
  refine ⟨h, ha, he, ?_⟩
  change h 0 = residue f 0 * deriv (fun z ↦ g 0 - g z) 0 at hv
  simpa only [hr, deriv_const_sub, neg_mul, one_mul, neg_neg] using hv


/-- Fixed-chart coefficients of a finite-dimensional differential space lie in a finite-dimensional analytic function space. -/
lemma RiemannRochEichler_finite_chart_space
    (hE : Module.finrank ℂ E = 1)
    (W : Submodule ℂ (TangentBundle 𝓘(ℂ, E) C → ℂ)) [Module.Finite ℂ W]
    (hw : ∀ w : W, HurwitzPrymRR_IsLinear w.1)
    (e p : C) (hp : p ∈ (extChartAt 𝓘(ℂ, E) e).source)
    (ha : ∀ w : W, AnalyticAt ℂ (HurwitzPrymRR_loc hE w.1 p) 0) :
    ∃ V : Submodule ℂ (ℂ → ℂ), Module.Finite ℂ V ∧
      (∀ w ∈ W, HurwitzPrymRR_loc hE w e ∈ V) ∧
      ∀ f ∈ V, AnalyticAt ℂ f
        ((b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) e p - extChartAt 𝓘(ℂ, E) e e)) := by
  let L : W →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun w ↦ HurwitzPrymRR_loc hE w.1 e
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨L.range, inferInstance, ?_, ?_⟩
  · intro w hw
    exact ⟨⟨w, hw⟩, rfl⟩
  · rintro f ⟨w, rfl⟩
    exact RiemannRochEichler_chart_analytic_of_loc hE w.1 (hw w) e p hp (ha w)


/-- Cancelling the diagonal pole in either variable yields the same derivative value. -/
lemma RiemannRochEichler_diagonal_values_agree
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
    (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) :
    let F := fun t ↦ residue (fun z ↦ HurwitzPrymRR_loc hE
      (K ((extChartAt 𝓘(ℂ, E) y).symm
        (extChartAt 𝓘(ℂ, E) y y + b4cov_lineEquiv hE t))) y z / z) 0
    ∃ U V : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ AnalyticAt ℂ V 0 ∧
      (fun z ↦ HurwitzPrymRR_loc hE (K y) y z * (g 0 - g z)) =ᶠ[𝓝[≠] 0] U ∧
      (fun z ↦ F z * (g z - g 0)) =ᶠ[𝓝[≠] 0] V ∧
      U 0 = deriv g 0 ∧ V 0 = deriv g 0 := by
  dsimp only
  obtain ⟨hm, ho, _, hr⟩ :=
    RiemannRochEichler_parameter_pole_data hE a ha b hb q y hq hy hyq K hK
  have hw := hK y hy hyq
  obtain ⟨U, hU, heU, hvU⟩ := RiemannRochEichler_diagonal_regular_value
    ((K y).property.2 y) (hw.2.2.1 y) hw.1 hg
  obtain ⟨V, hV, heV, hvV⟩ := RiemannRochEichler_cancel_simple_pole
    (hm y) (ho y) (hg.sub analyticAt_const) (sub_self (g 0))
  refine ⟨U, V, hU, hV, heU, heV, hvU, ?_⟩
  rw [hr, one_mul] at hvV
  change V 0 = deriv (fun z ↦ g z - g 0) 0 at hvV
  simpa only [deriv_sub_const] using hvV


/-- Simple pole bounds on the image of a family suffice for its graph residue formula. -/
lemma RiemannRochEichler_graph_residue_of_image_bounds
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ev : X → Module.Dual ℂ V) (hsep : ∀ v, (∀ z, ev z v = 0) → v = 0)
    (J : V →ₗ[ℂ] (ℂ → ℂ)) (F : ℂ → V) (x : ℂ)
    (hF : ∀ z, AnalyticAt ℂ (fun t ↦ ev z (F t)) x)
    (hJ : ∀ t, MeromorphicAt (J (F t)) x)
    (ho : ∀ t, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (J (F t)) x) :
    MeromorphicAt (fun z ↦ J (F z) z) x ∧
      residue (fun z ↦ J (F z) z) x = residue (J (F x)) x := by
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
  exact RiemannRochEichler_finite_family_graph_residue ev' hsep' (J.comp W.subtype) F' x
    hF (fun v ↦ (hb v).1) (fun v ↦ (hb v).2)


end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
