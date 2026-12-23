module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyAtlasDefs
public import HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

namespace HodgeLean.Foundations.Program.HurwitzFamilyAtlas

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

namespace HurwitzFamilyAtlasProofs

/-- The inverted coordinate `z ↦ 1 / z` of the sphere, read from `ℂ`, is holomorphic: it is the
inverse of the chart at `∞`.
Source: `b4cov_chartInf_symm`; Mathlib `contMDiffOn_symm_of_mem_maximalAtlas`. -/
theorem sphInv_coe_contMDiff :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂ ↦ b4cov_sphInv (z : OnePoint ℂ)) := by
  intro w
  have hmem : b4cov_chartInf ∈ atlas ℂ (OnePoint ℂ) := Or.inr rfl
  have hsrc : b4cov_sphInv (w : OnePoint ℂ) ∈ b4cov_chartInf.source := by
    rw [b4cov_chartInf_source]
    change b4cov_sphInv (b4cov_sphInv (w : OnePoint ℂ)) ≠ OnePoint.infty
    rw [b4cov_sphInv_involutive]
    exact OnePoint.coe_ne_infty w
  have hw : b4cov_chartInf (b4cov_sphInv (w : OnePoint ℂ)) = w := by
    rw [b4cov_chartInf_apply, b4cov_sphInv_involutive, b4cov_chart0_coe]
  have htgt : w ∈ b4cov_chartInf.target := hw ▸ b4cov_chartInf.map_source hsrc
  have hmax : b4cov_chartInf ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (OnePoint ℂ) :=
    IsManifold.subset_maximalAtlas hmem
  have h := (contMDiffOn_symm_of_mem_maximalAtlas hmax).contMDiffAt
    (b4cov_chartInf.open_target.mem_nhds htgt)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ (b4cov_chartInf_symm z).symm)

/-- A map into the sphere that is a holomorphic function of a chart is holomorphic.
Source: Mathlib `contMDiffOn_of_mem_maximalAtlas`, `ContMDiffAt.comp`,
`ContMDiffAt.congr_of_eventuallyEq`. -/
theorem contMDiffAt_of_chart_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace (E × ℂ) X] [IsManifold 𝓘(ℂ, E × ℂ) ω X]
    {φ : OpenPartialHomeomorph X (E × ℂ)} (hφ : φ ∈ atlas (E × ℂ) X) {y : X} (hy : y ∈ φ.source)
    {g : E × ℂ → OnePoint ℂ} (hg : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ω g (φ y))
    {σ : X → OnePoint ℂ} (hσ : ∀ x ∈ φ.source, σ x = g (φ x)) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ω σ y := by
  have hφs : ContMDiffOn 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ω φ φ.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)
  have h := hg.comp y (hφs.contMDiffAt (φ.open_source.mem_nhds hy))
  exact h.congr_of_eventuallyEq (Filter.eventually_of_mem (φ.open_source.mem_nhds hy) hσ)

end HurwitzFamilyAtlasProofs

theorem hurwitzFamilyAtlas_of_charts_aux
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] (β : B → E) (π : X → B)
    (C : B → Type) [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    (e : ∀ b, C b ≃ₜ {x // π x = b}) (r : ℕ) (f : ∀ b, C b → OnePoint ℂ)
    (σ : X → OnePoint ℂ) (p : E → Fin r → ℂ)
    (𝒜 : Set (OpenPartialHomeomorph X (E × ℂ)))
    (hcover : ∀ x, ∃ φ ∈ 𝒜, x ∈ φ.source)
    (hfibred : ∀ φ ∈ 𝒜, ∀ y ∈ φ.source, (φ y).1 = β (π y))
    (hcompat : ∀ φ ∈ 𝒜, ∀ ψ ∈ 𝒜,
      ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source)
    (hfibre : ∀ φ ∈ 𝒜, ∀ b, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : C b ↦ (φ (e b x).val).2) {x | (e b x).val ∈ φ.source})
    (hp : AnalyticOnNhd ℂ p (Set.range β))
    (hpinj : ∀ b, Function.Injective (p (β b)))
    (hσf : ∀ b (x : C b), σ (e b x).val = f b x)
    (hsheet : ∀ y : X, σ y ∉ Set.range (fun j ↦ (p (β (π y)) j : OnePoint ℂ)) →
      ∃ φ ∈ 𝒜, y ∈ φ.source ∧
        ((∀ x ∈ φ.source, σ x = ((φ x).2 : OnePoint ℂ)) ∨
          ∀ x ∈ φ.source, σ x = b4cov_sphInv ((φ x).2 : OnePoint ℂ)))
    (hpower : ∀ (y : X) (j : Fin r), σ y = (p (β (π y)) j : OnePoint ℂ) →
      ∃ φ ∈ 𝒜, y ∈ φ.source ∧ ∃ n : ℕ, 0 < n ∧
        ∀ x ∈ φ.source, σ x = ((p (β (π x)) j + (φ x).2 ^ n : ℂ) : OnePoint ℂ)) :
    ∃ A : HurwitzFamilyAtlas E β π C e r f σ p, A.chart.atlas = 𝒜 := by
  obtain ⟨A, hA⟩ := holomorphicFamilyAtlas_of_fibredCharts E β π C e 𝒜 hcover hfibred hcompat
    hfibre
  letI := A.chart
  haveI := A.manifold
  have hmem : ∀ {φ}, φ ∈ 𝒜 → φ ∈ atlas (E × ℂ) X := fun {φ} hφ ↦ by
    change φ ∈ A.chart.atlas
    rw [hA]
    exact hφ
  have hσ : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ω σ := by
    intro y
    by_cases hy : σ y ∈ Set.range (fun j ↦ (p (β (π y)) j : OnePoint ℂ))
    · obtain ⟨j, hj⟩ := hy
      obtain ⟨φ, hφ, hyφ, n, -, heq⟩ := hpower y j hj.symm
      have hpa : AnalyticAt ℂ (fun u : E ↦ p u j) (φ y).1 := by
        rw [hfibred φ hφ y hyφ]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) j).analyticAt _
          |>.comp (hp _ ⟨π y, rfl⟩)
      have hin : AnalyticAt ℂ (fun q : E × ℂ ↦ p q.1 j + q.2 ^ n) (φ y) :=
        (hpa.comp analyticAt_fst).add (analyticAt_snd.pow n)
      refine HurwitzFamilyAtlasProofs.contMDiffAt_of_chart_eq (hmem hφ) hyφ
        (g := fun q : E × ℂ ↦ ((p q.1 j + q.2 ^ n : ℂ) : OnePoint ℂ))
        ((b4cov_coe_contMDiff _).comp (φ y) hin.contDiffAt.contMDiffAt) fun x hx ↦ ?_
      rw [heq x hx, hfibred φ hφ x hx]
    · obtain ⟨φ, hφ, hyφ, h | h⟩ := hsheet y hy
      · exact HurwitzFamilyAtlasProofs.contMDiffAt_of_chart_eq (hmem hφ) hyφ
          (g := fun q : E × ℂ ↦ (q.2 : OnePoint ℂ))
          ((b4cov_coe_contMDiff _).comp (φ y) contDiff_snd.contMDiff.contMDiffAt) h
      · exact HurwitzFamilyAtlasProofs.contMDiffAt_of_chart_eq (hmem hφ) hyφ
          (g := fun q : E × ℂ ↦ b4cov_sphInv (q.2 : OnePoint ℂ))
          ((HurwitzFamilyAtlasProofs.sphInv_coe_contMDiff _).comp (φ y)
            contDiff_snd.contMDiff.contMDiffAt) h
  have hunr : ∀ b (x : C b),
      f b x ∉ Set.range (fun j ↦ (p (β b) j : OnePoint ℂ)) → ∃ s ∈ 𝓝 x, Set.InjOn (f b) s := by
    intro b x hx
    have hπ : ∀ z : C b, π (e b z).val = b := fun z ↦ (e b z).property
    have hy : σ (e b x).val ∉ Set.range (fun j ↦ (p (β (π (e b x).val)) j : OnePoint ℂ)) := by
      rw [hσf, hπ]
      exact hx
    obtain ⟨φ, hφ, hyφ, h⟩ := hsheet _ hy
    have hopen : IsOpen {z : C b | (e b z).val ∈ φ.source} :=
      φ.open_source.preimage (continuous_subtype_val.comp (e b).continuous)
    refine ⟨_, hopen.mem_nhds hyφ, fun z₁ h₁ z₂ h₂ h₁₂ ↦ ?_⟩
    have hs : σ (e b z₁).val = σ (e b z₂).val := by rw [hσf, hσf]; exact h₁₂
    have h2 : (φ (e b z₁).val).2 = (φ (e b z₂).val).2 := by
      rcases h with h | h
      · rw [h _ h₁, h _ h₂] at hs
        exact OnePoint.coe_injective hs
      · rw [h _ h₁, h _ h₂] at hs
        exact OnePoint.coe_injective (b4cov_sphInv_involutive.injective hs)
    have h1 : (φ (e b z₁).val).1 = (φ (e b z₂).val).1 := by
      rw [hfibred φ hφ _ h₁, hfibred φ hφ _ h₂, hπ, hπ]
    exact (e b).injective (Subtype.ext (φ.injOn h₁ h₂ (Prod.ext h1 h2)))
  have hpow : ∀ (y : X) (j : Fin r), σ y = (p (β (π y)) j : OnePoint ℂ) →
      ∃ φ ∈ atlas (E × ℂ) X, y ∈ φ.source ∧ ∃ n : ℕ, 0 < n ∧
        ∀ x ∈ φ.source, σ x = ((p (β (π x)) j + (φ x).2 ^ n : ℂ) : OnePoint ℂ) := by
    intro y j hj
    obtain ⟨φ, hφ, hyφ, n, hn, heq⟩ := hpower y j hj
    exact ⟨φ, hmem hφ, hyφ, n, hn, heq⟩
  exact ⟨{ toHolomorphicFamilyAtlas := A
           sphere_holomorphic := hσ
           branch_analytic := hp
           branch_injective := hpinj
           sphere_fibre := hσf
           unramified := hunr
           power_chart := hpow }, hA⟩

end HodgeLean.Foundations.Program.HurwitzFamilyAtlas
