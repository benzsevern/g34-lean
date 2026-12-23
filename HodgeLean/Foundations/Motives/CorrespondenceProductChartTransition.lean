module

public import HodgeLean.Foundations.Motives.CorrespondenceAnalyticManifoldLocalOrientation

@[expose] public section

/-! # Complex differentiability of original product-chart coordinate transitions -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An analytic product chart expressed through an analytic first-factor
chart has a complex-differentiable transition at the actual product point. -/
theorem differentiableAt_product_chart_transition
    (n r : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    (l : OpenPartialHomeomorph M (Fin n → ℂ))
    (hl : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω l l.source)
    (e : OpenPartialHomeomorph (M × (Fin r → ℂ)) (Fin (n + r) → ℂ))
    (he : ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin r → ℂ))
      𝓘(ℂ, Fin (n + r) → ℂ) ω e e.source)
    (x : M) (hx : x ∈ l.source) (hxe : (x, (0 : Fin r → ℂ)) ∈ e.source) :
    DifferentiableAt ℂ (fun z : (Fin n → ℂ) × (Fin r → ℂ) => e (l.symm z.1, z.2)) (l x, 0) := by
  have hli := a3b4a_classManifoldChart_inverse l hl
  have hi := (hli (l x) (l.map_source hx)).contMDiffAt (l.open_target.mem_nhds (l.map_source hx))
  have hf : ContMDiffAt 𝓘(ℂ, (Fin n → ℂ) × (Fin r → ℂ)) 𝓘(ℂ, Fin n → ℂ)
      ω Prod.fst (l x, (0 : Fin r → ℂ)) := contDiff_fst.contMDiff.contMDiffAt
  have hs : ContMDiffAt 𝓘(ℂ, (Fin n → ℂ) × (Fin r → ℂ)) 𝓘(ℂ, Fin r → ℂ)
      ω Prod.snd (l x, (0 : Fin r → ℂ)) := contDiff_snd.contMDiff.contMDiffAt
  have hfirst : ContMDiffAt 𝓘(ℂ, (Fin n → ℂ) × (Fin r → ℂ)) 𝓘(ℂ, Fin n → ℂ)
      ω (fun z => l.symm z.1) (l x, (0 : Fin r → ℂ)) := hi.comp (l x, 0) hf
  have hg : ContMDiffAt 𝓘(ℂ, (Fin n → ℂ) × (Fin r → ℂ))
      (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin r → ℂ)) ω
      (fun z => (l.symm z.1, z.2)) (l x, (0 : Fin r → ℂ)) := hfirst.prodMk hs
  have hh : ContMDiffAt (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin r → ℂ))
      𝓘(ℂ, Fin (n + r) → ℂ) ω e (l.symm (l x), (0 : Fin r → ℂ)) := by
    rw [l.left_inv hx]
    exact (he _ hxe).contMDiffAt (e.open_source.mem_nhds hxe)
  exact (hh.comp (l x, 0) hg).contDiffAt.analyticAt.differentiableAt

/-- An analytic chart on a product manifold has an analytic inverse in the
original product model, for every finite-dimensional complex target. -/
theorem contMDiffOn_productChart_inverse
    (n r : ℕ) {M F : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (e : OpenPartialHomeomorph (M × (Fin r → ℂ)) F)
    (he : ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin r → ℂ)) 𝓘(ℂ, F) ω e e.source) :
    ContMDiffOn 𝓘(ℂ, F) (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin r → ℂ)) ω e.symm e.target := by
  letI : ChartedSpace ((Fin n → ℂ) × (Fin r → ℂ)) (M × (Fin r → ℂ)) :=
    prodChartedSpace (Fin n → ℂ) M (Fin r → ℂ) (Fin r → ℂ)
  letI : IsManifold 𝓘(ℂ, (Fin n → ℂ) × (Fin r → ℂ)) ω (M × (Fin r → ℂ)) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℂ, Fin n → ℂ)) (I' := 𝓘(ℂ, Fin r → ℂ)) M (Fin r → ℂ)
  have he' : ContMDiffOn 𝓘(ℂ, (Fin n → ℂ) × (Fin r → ℂ)) 𝓘(ℂ, F) ω e e.source := by
    simpa only [modelWithCornersSelf_prod] using he
  have hi := a3b4a_classManifoldChart_inverse e he'
  simpa only [modelWithCornersSelf_prod] using hi

/-- The inverse coordinate transition from an analytic product chart to
an analytic first-factor chart is complex differentiable at the product point. -/
theorem differentiableAt_inverse_product_chart_transition
    (n r : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    (l : OpenPartialHomeomorph M (Fin n → ℂ))
    (hl : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω l l.source)
    (e : OpenPartialHomeomorph (M × (Fin r → ℂ)) (Fin (n + r) → ℂ))
    (he : ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin r → ℂ))
      𝓘(ℂ, Fin (n + r) → ℂ) ω e e.source)
    (x : M) (hx : x ∈ l.source) (hxe : (x, (0 : Fin r → ℂ)) ∈ e.source) :
    DifferentiableAt ℂ
      (fun z : Fin (n + r) → ℂ => (l (e.symm z).1, (e.symm z).2)) (e (x, 0)) := by
  have hei := contMDiffOn_productChart_inverse n r e he
  have hi := (hei (e (x, 0)) (e.map_source hxe)).contMDiffAt
    (e.open_target.mem_nhds (e.map_source hxe))
  have hlAt : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω l
      (e.symm (e (x, (0 : Fin r → ℂ)))).1 := by
    rw [e.left_inv hxe]
    exact (hl x hx).contMDiffAt (l.open_source.mem_nhds hx)
  have hf := hlAt.comp (e (x, 0)) hi.fst
  have hp := hf.prodMk hi.snd
  have hp' : ContMDiffAt 𝓘(ℂ, Fin (n + r) → ℂ)
      𝓘(ℂ, (Fin n → ℂ) × (Fin r → ℂ)) ω
      (fun z => (l (e.symm z).1, (e.symm z).2)) (e (x, 0)) := by
    rw [contMDiffAt_prod_module_iff]
    exact ⟨hf, hi.snd⟩
  exact hp'.contDiffAt.analyticAt.differentiableAt

end HodgeLean.Foundations.Motives
