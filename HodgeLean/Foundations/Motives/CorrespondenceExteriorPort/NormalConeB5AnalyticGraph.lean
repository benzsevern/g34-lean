module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ContinuousRoot
public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceFinite

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open Filter Topology Set
open HodgeLean.Foundations.Analytic

theorem a3b5_analyticAt_of_graph_zero {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (hf : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ContinuousAt f z) (hf0 : f 0 = 0)
    (hgraph : anf_IsAnalyticNear {p : (Fin n → ℂ) × ℂ | p.2 = f p.1} 0) :
    AnalyticAt ℂ f 0 := by
  obtain ⟨O, hO, h0O, κ, hκ, F, hF, hEq⟩ := hgraph
  have hv : Tendsto (fun w : ℂ ↦ ((0 : Fin n → ℂ), w)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto' 0 0 (by simp)
  obtain ⟨i, hi⟩ : ∃ i, analyticOrderAt (fun w : ℂ ↦ F i (0, w)) 0 ≠ ⊤ := by
    by_contra h
    push Not at h
    have hall : ∀ᶠ w : ℂ in 𝓝 0, ∀ i, F i (0, w) = 0 :=
      eventually_all.mpr fun i ↦ analyticOrderAt_eq_top.mp (h i)
    have hz : ∀ᶠ w : ℂ in 𝓝 0, w = 0 := by
      filter_upwards [hall, hv.eventually (hO.mem_nhds h0O)] with w hw hwO
      have hmem := (hEq (0, w) hwO).mpr hw
      simpa [hf0] using hmem
    obtain ⟨w, hw, hwne⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {w : ℂ | w ≠ 0} ∈ 𝓝[≠] 0)).exists
    exact hwne hw
  apply a3b5_continuous_root_of_regular_equation (F i) f (hF i 0 h0O) hi hf hf0
  have ht : Tendsto (fun z : Fin n → ℂ ↦ (z, f z)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, id_eq, hf0, Prod.mk_zero_zero] using
      (continuousAt_id (x := (0 : Fin n → ℂ))).prodMk hf.self_of_nhds
  filter_upwards [ht.eventually (hO.mem_nhds h0O)] with z hz
  exact (hEq (z, f z) hz).mp rfl i

#print axioms a3b5_analyticAt_of_graph_zero

theorem a3b5_analyticAt_of_graph {n : ℕ} (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ)
    (hf : ∀ᶠ z in 𝓝 x, ContinuousAt f z)
    (hgraph : anf_IsAnalyticNear {p : (Fin n → ℂ) × ℂ | p.2 = f p.1} (x, f x)) :
    AnalyticAt ℂ f x := by
  let g : (Fin n → ℂ) → ℂ := fun z ↦ f (x + z) - f x
  let σ : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ := fun p ↦ (x + p.1, f x + p.2)
  have hσ : ∀ p, AnalyticAt ℂ σ p := fun p ↦
    (analyticAt_const.add analyticAt_fst).prod (analyticAt_const.add analyticAt_snd)
  have hσ0 : σ 0 = (x, f x) := by simp [σ]
  have hggraph : anf_IsAnalyticNear {p : (Fin n → ℂ) × ℂ | p.2 = g p.1} 0 := by
    have hpre := anf_IsAnalyticNear.preimage hσ (by rw [hσ0]; exact hgraph)
    apply hpre.congr
    exact Eventually.of_forall fun p ↦ by simp [σ, g, eq_sub_iff_add_eq, add_comm]
  have ht : Tendsto (fun z : Fin n → ℂ ↦ x + z) (𝓝 0) (𝓝 x) :=
    (continuous_const.add continuous_id).tendsto' 0 x (add_zero x)
  have hgcont : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ContinuousAt g z := by
    filter_upwards [ht.eventually hf] with z hz
    exact (hz.comp (continuousAt_const.add continuousAt_id)).sub continuousAt_const
  have hg := a3b5_analyticAt_of_graph_zero g hgcont (by simp [g]) hggraph
  have hcomp := hg.comp_of_eq (f := fun z : Fin n → ℂ ↦ z - x)
    (analyticAt_id.sub analyticAt_const) (sub_self x)
  have hsum := hcomp.add (analyticAt_const (v := f x))
  convert hsum using 1
  ext z
  simp [Function.comp_def, g, add_sub_cancel_left]

#print axioms a3b5_analyticAt_of_graph

theorem a3b5_analyticAt_of_graph_general
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : E → ℂ) (x : E) (hf : ∀ᶠ z in 𝓝 x, ContinuousAt f z)
    (hgraph : anf_IsAnalyticNear {p : E × ℂ | p.2 = f p.1} (x, f x)) :
    AnalyticAt ℂ f x := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let g : (Fin (Module.finrank ℂ E) → ℂ) → ℂ := f ∘ e.symm
  have hgcont : ∀ᶠ z in 𝓝 (e x), ContinuousAt g z := by
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [ContinuousAt, e.symm_apply_apply] using e.symm.continuousAt (x := e x)
    filter_upwards [ht.eventually hf] with z hz
    exact hz.comp e.symm.continuousAt
  have hggraph : anf_IsAnalyticNear {p | p.2 = g p.1} (e x, g (e x)) := by
    have h := anf_IsAnalyticNear.preimage
      (S := {p : E × ℂ | p.2 = f p.1}) (y₀ := (e x, g (e x)))
      (φ := fun p : (Fin (Module.finrank ℂ E) → ℂ) × ℂ ↦ (e.symm p.1, p.2))
      (fun p ↦ (e.symm.analyticAt _ |>.comp analyticAt_fst).prod analyticAt_snd)
      (by simpa [g] using hgraph)
    exact h
  have hg := a3b5_analyticAt_of_graph g (e x) hgcont hggraph
  simpa [Function.comp_def, g] using hg.comp (e.analyticAt x)

#print axioms a3b5_analyticAt_of_graph_general

theorem a3b5_scalar_graph_of_vector_graph
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (f : E → (Fin m → ℂ)) (x : E) (hf : ContinuousAt f x)
    (hgraph : anf_IsAnalyticNear {p : E × (Fin m → ℂ) | p.2 = f p.1} (x, f x))
    (j : Fin m) : anf_IsAnalyticNear {p : E × ℂ | p.2 = f p.1 j} (x, f x j) := by
  obtain ⟨O, hO, hxO, κ, hκ, F, hF, hEq⟩ := hgraph
  let π : (E × ℂ) × (Fin m → ℂ) → E × (Fin m → ℂ) := fun p ↦ (p.1.1, p.2)
  let A : Set ((E × ℂ) × (Fin m → ℂ)) := {p | p.2 = f p.1.1 ∧ p.1.2 = p.2 j}
  have hA : anf_IsAnalyticNear A ((x, f x j), f x) := by
    refine ⟨π ⁻¹' O, hO.preimage (by fun_prop), hxO, κ ⊕ Unit, inferInstance,
      Sum.elim (fun i p ↦ F i (π p)) (fun _ p ↦ p.1.2 - p.2 j), ?_, ?_⟩
    · intro i p hp
      cases i with
      | inl i =>
        change AnalyticAt ℂ (fun p ↦ F i (π p)) p
        exact (hF i (π p) hp).comp
          (((ContinuousLinearMap.fst ℂ E ℂ).comp
            (ContinuousLinearMap.fst ℂ (E × ℂ) (Fin m → ℂ))).analyticAt p |>.prod analyticAt_snd)
      | inr i =>
        change AnalyticAt ℂ (fun p : (E × ℂ) × (Fin m → ℂ) ↦ p.1.2 - p.2 j) p
        exact (((ContinuousLinearMap.snd ℂ E ℂ).comp
          (ContinuousLinearMap.fst ℂ (E × ℂ) (Fin m → ℂ))).analyticAt p).sub
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j).comp
            (ContinuousLinearMap.snd ℂ (E × ℂ) (Fin m → ℂ))).analyticAt p)
    · intro p hp
      change (p.2 = f p.1.1 ∧ p.1.2 = p.2 j) ↔ _
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
      exact and_congr (hEq (π p) hp) (by simp)
  obtain ⟨ρ, hρ, helim⟩ := anf_eliminate m hA ⟨1, one_pos, fun w _ hw ↦ hw.1⟩
  have hproj := helim ρ hρ le_rfl
  have hcont : ContinuousAt (fun y : E × ℂ ↦ f y.1) (x, f x j) :=
    hf.comp continuousAt_fst
  have hsmall : ∀ᶠ y in 𝓝 (x, f x j), dist (f y.1) (f x) < ρ :=
    hcont.eventually (Metric.ball_mem_nhds (f x) hρ)
  apply hproj.congr
  filter_upwards [hsmall] with y hy
  change (∃ w, dist w (f x) < ρ ∧ w = f y.1 ∧ y.2 = w j) ↔ y.2 = f y.1 j
  constructor
  · rintro ⟨w, _, rfl, hw⟩
    exact hw
  · intro h
    exact ⟨f y.1, hy, rfl, h⟩

#print axioms a3b5_scalar_graph_of_vector_graph

end HodgeLean.Adapters
