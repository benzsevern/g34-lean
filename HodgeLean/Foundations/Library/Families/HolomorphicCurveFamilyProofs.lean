module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.HolomorphicCurveFamilyDefs
public import HodgeLean.Foundations.Library.Hurwitz.PowerRootRegularity
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Geometry.Manifold.IsManifold.Basic

public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

theorem holomorphicFamilyAtlas_of_fibredCharts_aux
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] (β : B → E) (π : X → B)
    (C : B → Type) [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    (e : ∀ b, C b ≃ₜ {x // π x = b})
    (𝒜 : Set (OpenPartialHomeomorph X (E × ℂ)))
    (hcover : ∀ x, ∃ φ ∈ 𝒜, x ∈ φ.source)
    (hfibred : ∀ φ ∈ 𝒜, ∀ y ∈ φ.source, (φ y).1 = β (π y))
    (hcompat : ∀ φ ∈ 𝒜, ∀ ψ ∈ 𝒜,
      ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source)
    (hfibre : ∀ φ ∈ 𝒜, ∀ b, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : C b ↦ (φ (e b x).val).2) {x | (e b x).val ∈ φ.source}) :
    ∃ A : HolomorphicFamilyAtlas E β π C e, A.chart.atlas = 𝒜 := by
  let cs : ChartedSpace (E × ℂ) X :=
    { atlas := 𝒜
      chartAt := fun x ↦ (hcover x).choose
      mem_chart_source := fun x ↦ (hcover x).choose_spec.2
      chart_mem_atlas := fun x ↦ (hcover x).choose_spec.1 }
  letI := cs
  have hman : IsManifold 𝓘(ℂ, E × ℂ) ω X := by
    apply isManifold_of_contDiffOn
    intro φ ψ hφ hψ
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
      Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id] using
      hcompat φ hφ ψ hψ
  refine ⟨{ chart := cs, manifold := hman, fibred := hfibred, holomorphic_fibre := ?_ }, rfl⟩
  intro b x₀
  have hφ : chartAt (E × ℂ) (e b x₀).val ∈ 𝒜 := chart_mem_atlas (E × ℂ) (e b x₀).val
  have hcont : Continuous fun x : C b ↦ (e b x).val :=
    continuous_subtype_val.comp (e b).continuous
  have hO : IsOpen {x : C b | (e b x).val ∈ (chartAt (E × ℂ) (e b x₀).val).source} :=
    (chartAt (E × ℂ) (e b x₀).val).open_source.preimage hcont
  have hx₀ : x₀ ∈ {x : C b | (e b x).val ∈ (chartAt (E × ℂ) (e b x₀).val).source} :=
    mem_chart_source (E × ℂ) (e b x₀).val
  rw [contMDiffAt_iff_target]
  refine ⟨hcont.continuousAt, ?_⟩
  have hw := (hfibre _ hφ b).contMDiffAt (hO.mem_nhds hx₀)
  have hpair : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ω
      (fun x : C b ↦ (β b, (chartAt (E × ℂ) (e b x₀).val (e b x).val).2)) x₀ :=
    contMDiffAt_const.prodMk_space hw
  refine hpair.congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hx₀] with x hx
  refine Prod.ext ?_ rfl
  exact (hfibred _ hφ _ hx).trans (congrArg β (e b x).property)

theorem root_contMDiffOn_of_pow_eq_aux {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] {O : Set C} (hO : IsOpen O) {f w : C → ℂ}
    (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f O) (hw : ContinuousOn w O) {e : ℕ} (he : 0 < e)
    (hpow : ∀ x ∈ O, w x ^ e = f x) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω w O := by
  -- The one-variable statement: a continuous root of a holomorphic function is holomorphic.
  have key : ∀ {U : Set ℂ}, IsOpen U → ∀ {F g : ℂ → ℂ}, DifferentiableOn ℂ F U →
      ContinuousOn g U → (∀ z ∈ U, g z ^ e = F z) → DifferentiableOn ℂ g U := by
    intro U hU F g hF hg hgF z hz
    have hUz : U ∈ 𝓝 z := hU.mem_nhds hz
    have hroot : ∀ y ∈ U, F y ≠ 0 → DifferentiableAt ℂ g y := by
      intro y hy hFy
      have hgy : g y ≠ 0 := fun h0 ↦ hFy (by rw [← hgF y hy, h0, zero_pow he.ne'])
      have hp : DifferentiableAt ℂ (fun z ↦ g z ^ e) y :=
        (hF.differentiableAt (hU.mem_nhds hy)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hgF z hz)
      exact HodgeLean.Foundations.Library.Hurwitz.differentiableAt_continuous_power_root he
        (hg.continuousAt (hU.mem_nhds hy)) hgy hp
    rcases (hF.analyticAt hUz).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · have hg0 : g =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [h0, hUz] with y hy hyU
        exact (pow_eq_zero_iff he.ne').1 ((hgF y hyU).trans hy)
      exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hg0).differentiableWithinAt
    · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (hg.continuousAt hUz)).differentiableAt.differentiableWithinAt
      filter_upwards [hne, nhdsWithin_le_nhds hUz] with y hy hyU
      exact hroot y hyU hy
  -- Read it in the charts of `C`.
  rw [contMDiffOn_iff] at hf ⊢
  refine ⟨hw, fun x y ↦ ?_⟩
  have hfx := hf.2 x y
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, Set.preimage_univ,
    Set.inter_univ, PartialEquiv.refl_coe, Function.id_comp] at hfx ⊢
  have hS : IsOpen ((extChartAt 𝓘(ℂ, ℂ) x).target ∩ (extChartAt 𝓘(ℂ, ℂ) x).symm ⁻¹' O) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hO
  refine (key hS (hfx.differentiableOn (by simp)) ?_ ?_).contDiffOn hS
  · exact hw.comp ((continuousOn_extChartAt_symm x).mono Set.inter_subset_left)
      fun z hz ↦ hz.2
  · exact fun z hz ↦ hpow _ hz.2

end HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
