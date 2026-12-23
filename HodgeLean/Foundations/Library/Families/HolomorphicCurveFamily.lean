module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.HolomorphicCurveFamilyProofs

/-! Implication from a covering family of fibred local charts with analytic transitions and
holomorphic fibre coordinates to a holomorphic family atlas on the total space of a family of
curves (`HolomorphicFamilyAtlas`), and, conversely, the holomorphic fibre coordinates that such an
atlas gives every fibre. The G34 instance is `PrintedWindowHolomorphicFamily`. The existence of the
fibred charts for any particular family is not claimed here. -/

public section

noncomputable section

open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] (β : B → E) (π : X → B)
    (C : B → Type) [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    (e : ∀ b, C b ≃ₜ {x // π x = b})

/-- **Gluing fibred charts.** A family `𝒜` of charts of the total space `X` into `E × ℂ` that
covers `X`, whose first component is the base coordinate of the projection, whose transition
maps are complex analytic, and which restrict to holomorphic coordinates on every fibre
`e b : C b ≃ₜ π⁻¹(b)`, is the atlas of a holomorphic family atlas.
Source: Kodaira, *Complex Manifolds and Deformation of Complex Structures*, §2.1 (a complex
analytic family is given by coordinate charts `(t, z)` with holomorphic transitions
`(t, z) ↦ (t, f(t, z))`); Lee, *Introduction to Smooth Manifolds*, 2nd ed., Lemma 1.35 (smooth
manifold chart lemma); Mathlib `isManifold_of_contDiffOn`. -/
theorem holomorphicFamilyAtlas_of_fibredCharts
    (𝒜 : Set (OpenPartialHomeomorph X (E × ℂ)))
    (hcover : ∀ x, ∃ φ ∈ 𝒜, x ∈ φ.source)
    (hfibred : ∀ φ ∈ 𝒜, ∀ y ∈ φ.source, (φ y).1 = β (π y))
    (hcompat : ∀ φ ∈ 𝒜, ∀ ψ ∈ 𝒜,
      ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source)
    (hfibre : ∀ φ ∈ 𝒜, ∀ b, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : C b ↦ (φ (e b x).val).2) {x | (e b x).val ∈ φ.source}) :
    ∃ A : HolomorphicFamilyAtlas E β π C e, A.chart.atlas = 𝒜 :=
  holomorphicFamilyAtlas_of_fibredCharts_aux E β π C e 𝒜 hcover hfibred hcompat hfibre

example (𝒜 : Set (OpenPartialHomeomorph X (E × ℂ)))
    (hcover : ∀ x, ∃ φ ∈ 𝒜, x ∈ φ.source)
    (hfibred : ∀ φ ∈ 𝒜, ∀ y ∈ φ.source, (φ y).1 = β (π y))
    (hcompat : ∀ φ ∈ 𝒜, ∀ ψ ∈ 𝒜,
      ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source)
    (hfibre : ∀ φ ∈ 𝒜, ∀ b, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : C b ↦ (φ (e b x).val).2) {x | (e b x).val ∈ φ.source}) :
    Nonempty (HolomorphicFamilyAtlas E β π C e) :=
  let ⟨A, _⟩ := holomorphicFamilyAtlas_of_fibredCharts E β π C e 𝒜 hcover hfibred hcompat hfibre
  ⟨A⟩

/-- **Continuous roots on a Riemann surface are holomorphic.** On an open subset `O` of a complex
curve, a continuous `w` whose `e`-th power (`e > 0`) is a holomorphic function `f` is holomorphic,
also at the zeros of `f`. This is the fibre half of a moving power chart: on `C_b`, the power
coordinate `w` with `w^e = z ∘ map_b − a(b)` restricts to a holomorphic coordinate, which is the
last hypothesis of `holomorphicFamilyAtlas_of_fibredCharts`. Source: Forster, *Lectures on Riemann
Surfaces*, Theorem 2.1 (local normal form) and the Riemann removable singularities theorem; the
one-variable case is `b6a_contDiffAt_complex_root`
(`HurwitzFamilyAnalyticB62bRootRemovable.lean:14`), read in the charts of `C`. -/
theorem root_contMDiffOn_of_pow_eq {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] {O : Set C} (hO : IsOpen O) {f w : C → ℂ}
    (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f O) (hw : ContinuousOn w O) {e : ℕ} (he : 0 < e)
    (hpow : ∀ x ∈ O, w x ^ e = f x) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω w O :=
  root_contMDiffOn_of_pow_eq_aux hO hf hw he hpow

/-- The square root of `z²` on `ℂ` (with `w = id`, `f = z²`) is an instance.
Source: `root_contMDiffOn_of_pow_eq`. -/
example : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂ ↦ z) Set.univ :=
  root_contMDiffOn_of_pow_eq isOpen_univ
    (f := fun z : ℂ ↦ z ^ 2) ((contDiff_id.pow 2).contMDiff.contMDiffOn)
    continuous_id.continuousOn (e := 2) two_pos (fun _ _ ↦ rfl)

variable {E β π C e}

/-- **Application toward unit 4: every chart restricts to a holomorphic coordinate on every
fibre.** For a chart `φ` of a holomorphic family atlas, `x ↦ (φ (e b x)).2` is holomorphic on the
part of `C b` that `φ` sees. This is the coordinate in which `b63e_relForm` writes a relative form
as `a(φ x) · d(φ x).2`, and in which unit 3 asks for coefficients holomorphic in `(b, z)`; it is
also the converse of the last hypothesis of `holomorphicFamilyAtlas_of_fibredCharts`.
Source: Mathlib `contMDiffOn_of_mem_maximalAtlas`, `ContMDiffOn.comp`, `contDiff_snd`. -/
theorem HolomorphicFamilyAtlas.fibreCoordinate_contMDiffOn
    (A : HolomorphicFamilyAtlas E β π C e) (b : B) {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : φ ∈ A.chart.atlas) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C b ↦ (φ (e b x).val).2)
      {x | (e b x).val ∈ φ.source} := by
  letI := A.chart
  haveI := A.manifold
  have hφ' : ContMDiffOn 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ω φ φ.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)
  have h := hφ'.comp (A.holomorphic_fibre b).contMDiffOn (fun x hx ↦ hx)
  exact (contDiff_snd (𝕜 := ℂ) (E := E) (F := ℂ)).contMDiff.comp_contMDiffOn h

example (A : HolomorphicFamilyAtlas E β π C e) (b : B) {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : φ ∈ A.chart.atlas) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C b ↦ (φ (e b x).val).2)
      {x | (e b x).val ∈ φ.source} :=
  A.fibreCoordinate_contMDiffOn b hφ

/-- **Application toward unit 4: the chart at every point is fibred** (the hypothesis `hA` of
`b63e_loop_period_analytic`, for a total space that is not a product): the chart of the atlas at
`y` contains `y` and has the base coordinate of the projection as its first component.
Source: Mathlib `chart_mem_atlas`, `mem_chart_source`; `HolomorphicFamilyAtlas.fibred`. -/
theorem HolomorphicFamilyAtlas.chartAt_fibred (A : HolomorphicFamilyAtlas E β π C e) (y : X) :
    @chartAt (E × ℂ) _ X _ A.chart y ∈ A.chart.atlas ∧ y ∈ (@chartAt (E × ℂ) _ X _ A.chart y).source ∧
      ∀ z ∈ (@chartAt (E × ℂ) _ X _ A.chart y).source,
        (@chartAt (E × ℂ) _ X _ A.chart y z).1 = β (π z) := by
  letI := A.chart
  exact ⟨chart_mem_atlas (E × ℂ) y, mem_chart_source (E × ℂ) y,
    A.fibred _ (chart_mem_atlas (E × ℂ) y)⟩

example (A : HolomorphicFamilyAtlas E β π C e) (y : X) :
    y ∈ (@chartAt (E × ℂ) _ X _ A.chart y).source :=
  (A.chartAt_fibred y).2.1

end HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
