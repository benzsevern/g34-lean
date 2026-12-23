module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyAtlasProofs

/-! Implication from a covering family of fibred charts (sheet charts, in which the sphere map is
the fibre coordinate or its inverse, and moving power charts, in which it is `p (β ·) j + w ^ n`) to
a Hurwitz family atlas (`HurwitzFamilyAtlas`, route (i)), and the local data that such an atlas
gives unit i.2: the cover maps are continuous, the outer regions are open and the cover maps are
locally injective there, the branch shifts `ε_j = p (·) j − p (β c) j` are analytic and vanish at
`c`, and every point over a branch value lies in a fibred chart with holomorphic fibre coordinate
`w` and `σ = p (β c) j + ε_j + w ^ n`. The existence of the charts for any particular family is not
claimed here. -/

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

namespace HodgeLean.Foundations.Program.HurwitzFamilyAtlas

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] (β : B → E) (π : X → B)
    (C : B → Type) [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    (e : ∀ b, C b ≃ₜ {x // π x = b}) (r : ℕ) (f : ∀ b, C b → OnePoint ℂ)
    (σ : X → OnePoint ℂ) (p : E → Fin r → ℂ)

/-- **Gluing sheet and power charts into a Hurwitz family atlas.** Fibred charts `𝒜` as in
`holomorphicFamilyAtlas_of_fibredCharts`, with analytic injective branch positions `p`, a sphere map
`σ` restricting to the cover maps `f b`, a sheet chart at every point off the branch values (in
which `σ` is the fibre coordinate, or its inverse near `∞`) and a moving power chart at every point
over a branch value (in which `σ = p (β ·) j + w ^ n`), form the atlas of a Hurwitz family atlas.
Source: Fulton, Ann. of Math. 90 (1969), 542–575 (local structure of Hurwitz families; citation not
checked against the text); Forster, *Lectures on Riemann Surfaces*, GTM 81 (1981), §2 Thm 2.1 (local
power form of a holomorphic map) and §4 (unbranched points are local homeomorphisms); citation not
checked against the text; weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 472 (local form
`z ↦ z ^ e` near a branch point; checked against source); `holomorphicFamilyAtlas_of_fibredCharts`.
-/
theorem hurwitzFamilyAtlas_of_charts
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
    ∃ A : HurwitzFamilyAtlas E β π C e r f σ p, A.chart.atlas = 𝒜 :=
  hurwitzFamilyAtlas_of_charts_aux E β π C e r f σ p 𝒜 hcover hfibred hcompat hfibre hp hpinj hσf
    hsheet hpower

example (𝒜 : Set (OpenPartialHomeomorph X (E × ℂ)))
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
    Nonempty (HurwitzFamilyAtlas E β π C e r f σ p) :=
  let ⟨A, _⟩ := hurwitzFamilyAtlas_of_charts E β π C e r f σ p 𝒜 hcover hfibred hcompat hfibre
    hp hpinj hσf hsheet hpower
  ⟨A⟩

variable {E β π C e r f σ p}

/-- **Application toward unit i.2: the cover maps are continuous.** `f b = σ ∘ e b` with `σ`
holomorphic.
Source: `HurwitzFamilyAtlas.sphere_fibre`, `HurwitzFamilyAtlas.sphere_holomorphic`. -/
theorem HurwitzFamilyAtlas.cover_continuous (A : HurwitzFamilyAtlas E β π C e r f σ p) (b : B) :
    Continuous (f b) := by
  letI := A.chart
  have h : f b = fun x ↦ σ (e b x).val := funext fun x ↦ (A.sphere_fibre b x).symm
  rw [h]
  exact A.sphere_holomorphic.continuous.comp (continuous_subtype_val.comp (e b).continuous)

example (A : HurwitzFamilyAtlas E β π C e r f σ p) (b : B) : Continuous (f b) :=
  A.cover_continuous b

/-- **Application toward unit i.2: the outer region of a fibre.** For `0 ≤ ρ`, the outer region
`O` of `C c` (the points whose image lies outside the closed `ρ`-discs about the branch values
`p (β c) j`) is open, and the cover map `f c` is locally injective at every point of `O`. This is
the region on which i.2's trivialisation is stationary.
Source: `HurwitzFamilyAtlas.unramified`; Mathlib `IsCompact.image`, `IsCompact.isClosed`
(the sphere is Hausdorff). -/
theorem HurwitzFamilyAtlas.outerRegion_isOpen_injOn (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (c : B) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsOpen (outerRegion f (fun b ↦ p (β b)) c ρ) ∧
      ∀ x ∈ outerRegion f (fun b ↦ p (β b)) c ρ, ∃ s ∈ 𝓝 x, Set.InjOn (f c) s := by
  constructor
  · let K : Set ℂ := ⋃ j : Fin r, Metric.closedBall (p (β c) j) ρ
    have hK : IsCompact K := isCompact_iUnion fun j ↦ isCompact_closedBall _ _
    have hcl : IsClosed (((↑) : ℂ → OnePoint ℂ) '' K) :=
      (hK.image OnePoint.continuous_coe).isClosed
    have heq : outerRegion f (fun b ↦ p (β b)) c ρ = f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' K)ᶜ := by
      ext x
      constructor
      · rintro h ⟨z, hzK, hz⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hzK
        exact absurd (h j z hz.symm) (not_lt.2 (Metric.mem_closedBall.1 hj))
      · intro h j z hz
        by_contra hlt
        exact h ⟨z, Set.mem_iUnion.2 ⟨j, Metric.mem_closedBall.2 (not_lt.1 hlt)⟩, hz.symm⟩
    rw [heq]
    exact hcl.isOpen_compl.preimage (A.cover_continuous c)
  · intro x hx
    refine A.unramified c x ?_
    rintro ⟨j, hj⟩
    have h : ρ < dist (p (β c) j) (p (β c) j) := hx j (p (β c) j) hj.symm
    rw [dist_self] at h
    exact absurd hρ (not_le.2 h)

example (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) :
    IsOpen (outerRegion f (fun b ↦ p (β b)) c 0) :=
  (A.outerRegion_isOpen_injOn c le_rfl).1

/-- **Application toward units i.2 and i.3: the branch shifts.** For every `c` and `j`, the shift
`ε_j u = p u j − p (β c) j` of unit i.3 is analytic near every base coordinate and vanishes at
`β c`.
Source: `HurwitzFamilyAtlas.branch_analytic`; Mathlib `ContinuousLinearMap.analyticAt`,
`AnalyticAt.sub`. -/
theorem HurwitzFamilyAtlas.branchShift_analytic (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (c : B) (j : Fin r) :
    AnalyticOnNhd ℂ (fun u ↦ p u j - p (β c) j) (Set.range β) ∧ p (β c) j - p (β c) j = 0 :=
  ⟨fun u hu ↦ ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) j).analyticAt _
    |>.comp (A.branch_analytic u hu)).sub analyticAt_const, sub_self _⟩

example (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) (j : Fin r) :
    AnalyticAt ℂ (fun u ↦ p u j - p (β c) j) (β c) :=
  (A.branchShift_analytic c j).1 _ ⟨c, rfl⟩

/-- **Application toward units i.2 and i.3: the moving power charts in plumbing form.** At every
point `y` over a branch value `p (β (π y)) j`, and for every reference parameter `c`, there is a
chart `φ` of the atlas containing `y`, fibred over the base coordinate, whose fibre coordinate
`w = (φ ·).2` is holomorphic on every fibre, and in which
`σ = p (β c) j + ε_j (β (π ·)) + w ^ n` with `0 < n`: this is the gluing relation
`w ^ n = u ^ n − ε_j` of `rf4_Plumbing` with `u ^ n = σ − p (β c) j`.
Source: `HurwitzFamilyAtlas.power_chart`, `HolomorphicFamilyAtlas.fibred`,
`HolomorphicFamilyAtlas.fibreCoordinate_contMDiffOn`. -/
theorem HurwitzFamilyAtlas.moving_power_chart (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (c : B) (y : X) (j : Fin r) (hy : σ y = (p (β (π y)) j : OnePoint ℂ)) :
    ∃ φ ∈ A.chart.atlas, y ∈ φ.source ∧
      (∀ x ∈ φ.source, (φ x).1 = β (π x)) ∧
      (∀ b, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C b ↦ (φ (e b x).val).2)
        {x | (e b x).val ∈ φ.source}) ∧
      ∃ n : ℕ, 0 < n ∧ ∀ x ∈ φ.source,
        σ x = ((p (β c) j + (p (β (π x)) j - p (β c) j) + (φ x).2 ^ n : ℂ) : OnePoint ℂ) := by
  letI := A.chart
  obtain ⟨φ, hφ, hyφ, n, hn, heq⟩ := A.power_chart y j hy
  refine ⟨φ, hφ, hyφ, A.fibred φ hφ,
    fun b ↦ A.toHolomorphicFamilyAtlas.fibreCoordinate_contMDiffOn b hφ, n, hn, fun x hx ↦ ?_⟩
  rw [heq x hx, add_sub_cancel]

example (A : HurwitzFamilyAtlas E β π C e r f σ p) (y : X) (j : Fin r)
    (hy : σ y = (p (β (π y)) j : OnePoint ℂ)) :
    ∃ φ ∈ A.chart.atlas, y ∈ φ.source :=
  let ⟨φ, hφ, hyφ, _⟩ := A.moving_power_chart (π y) y j hy
  ⟨φ, hφ, hyφ⟩

end HodgeLean.Foundations.Program.HurwitzFamilyAtlas
