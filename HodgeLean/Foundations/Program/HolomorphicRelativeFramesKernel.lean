module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesKernelProofs

/-! # Relative forms from the kernel of a family plumbing datum (route (ii), units ii.1 and ii.2)
Implication, over a family plumbing datum `F : AtlasFamilyPlumbing A U D` of a holomorphic family
atlas, from an analytic family of kernel elements of `δ_{ε(t)}` to a relative holomorphic form
(`relForm_of_kernel_atlas`, the atlas form of `rf5_relForm_of_kernel`), and from a rank input
(the genus of the fibres is constant near `c`) to the extension of every holomorphic form on the
fibre `C c` to a relative form over a neighbourhood (`relForm_extension_of_plumbing_of_finrank`,
the atlas form of `rf5_relForm_extend`). Both have their bodies here, derived from the compiled G32 operator
facts (`rf4_kernel_equiv`, `rf4_ker_finrank`, `rf4_delta_isFredholm`, `rf4_delta_analytic`) and
the analytic kernel frame `b63r_analytic_kernel_frame`. The closure has no `Papers` module.

Not claimed: any plumbing datum of a specific family (route (i), `exists_atlasFamilyPlumbing`), and the rank input
itself, which needs the topological invariance of the genus (`b63e_holForm_finrank_homeomorph`, whose module imports
`Papers`); the Papers-side module `HolomorphicRelativeFramesKernelGenus` combines the two into the statement of
`relForm_extension_of_plumbing` (`relForm_extension_of_plumbing_of_genus`).
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

namespace HodgeLean.Foundations.Program.HolomorphicRelativeFrames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}}

open HodgeLean.Foundations.Program.HolomorphicRelativeFramesKernelProofs in
/-- **Unit ii.1: kernel families glue to relative forms.** Over a family plumbing datum on `U`, an
analytic family `k` of source data on an open set `Ω` of base coordinates whose values `k (β b)` lie
in the kernel of `δ_{ε(β b)}` for `b ∈ U` glues to a relative holomorphic form over `U ∩ β⁻¹ Ω`.
Fibrewise holomorphy is `rf4_kernel_equiv`; in a chart of the atlas the coefficient is the outer
coefficient `α_i(U_i) ∂_z U_i` over the outer region and the sector coefficient in the disc
coordinate over each inner piece, analytic because `outerTot`, `wTot`, `ε` and `k` are; the two
agree on the annulus because `k (β b)` is a kernel element (`rf5_glue_eq_sector`). Source:
`rf5_relForm_of_kernel` (`RelativeFrameCharts.lean`, the G32 polydisc instance); Griffiths, *Periods
of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968), §1 (relative holomorphic forms;
citation not checked against the text); Forster, *Lectures on Riemann Surfaces*, §9 (a holomorphic
`1`-form is `f(z) dz` in a chart; citation not checked against the text). The paper weil-qsqrt3 v1.5
states no lemma with this content: it uses the fact in §8.2, paragraph before Lemma 8.3 (TeX l. 494,
`ψ` holomorphic on the polydisc), through unit ii.2 (checked against source). -/
theorem relForm_of_kernel_atlas [FiniteDimensional ℂ E]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Function.Injective β)
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} {U : Set B} (F : AtlasFamilyPlumbing A U D)
    {Ω : Set E} (hΩ : IsOpen Ω) (k : E → rf4_Src D) (hk : AnalyticOnNhd ℂ k Ω)
    (hker : ∀ b : U, β b ∈ Ω → k (β b) ∈ (rf4_delta D (F.ε (β b))).ker) :
    atlasRelGlue F Ω k ∈ relForm A (U ∩ β ⁻¹' Ω) :=
  relForm_of_kernel_atlas_aux A hβ F hΩ k hk hker

/-- The zero family glues to a relative form over every `U ∩ β⁻¹ Ω`. -/
example [FiniteDimensional ℂ E]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Function.Injective β)
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} {U : Set B} (F : AtlasFamilyPlumbing A U D)
    {Ω : Set E} (hΩ : IsOpen Ω) :
    atlasRelGlue F Ω (fun _ ↦ 0) ∈ relForm A (U ∩ β ⁻¹' Ω) :=
  relForm_of_kernel_atlas A hβ F hΩ (fun _ ↦ 0) analyticOnNhd_const
    fun _ _ ↦ (rf4_delta D _).ker.zero_mem

open HodgeLean.Foundations.Program.HolomorphicRelativeFramesKernelProofs in
/-- **Unit ii.2: forms on a fibre extend over a plumbing datum.** Over a family plumbing datum on an
open `U ∋ c`, if the genus of the fibres is constant near `c` (`hrank`), every holomorphic form `η`
on `C c` is the restriction of a relative form over an open `W` with `c ∈ W ⊆ U`. The operators
`δ_{ε(β b)}` form an analytic family (`rf4_delta_analytic`), Fredholm at `c`
(`rf4_delta_isFredholm`), with kernel `Ω¹(C b)` (`rf4_kernel_equiv`) of constant rank
(`rf4_ker_finrank` and `hrank`); `b63r_analytic_kernel_frame`, through a linear equivalence
`E ≃ ℂ^k`, gives an analytic kernel frame near `β c`, and the kernel family through the kernel
element of `η` glues to the relative form by `relForm_of_kernel_atlas`. The input `hrank` replaces
the call to `b63e_holForm_finrank_homeomorph` in the G32 proof, whose module imports `Papers`.
Source: `rf5_relForm_extend` (`RelativeFrameCharts.lean`, the G32 polydisc instance);
`b63r_analytic_kernel_frame` (`FredholmAnalytic.lean`); Kato, *Perturbation Theory for Linear
Operators*, 2nd ed., Ch. VII, §1 (holomorphic families of operators; citation not checked against
the text); weil-qsqrt3 v1.5, §8.2, paragraph before Lemma 8.3 (TeX l. 494: the lifted period map
near a boundary point, with `ψ` holomorphic on the polydisc; checked against source). The paper uses
this fact there and does not state it as a lemma. -/
theorem relForm_extension_of_plumbing_of_finrank [FiniteDimensional ℂ E] [TopologicalSpace B]
    [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)] [∀ b, ConnectedSpace (C b)]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β)
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} {U : Set B} (hU : IsOpen U)
    (F : AtlasFamilyPlumbing A U D) {c : B} (hc : c ∈ U)
    (hrank : ∀ᶠ b in 𝓝 c,
      Module.finrank ℂ (b3_HolForm ℂ (C b)) = Module.finrank ℂ (b3_HolForm ℂ (C c)))
    (η : b3_HolForm ℂ (C c)) :
    ∃ W : Set B, IsOpen W ∧ c ∈ W ∧ W ⊆ U ∧ ∃ θ : relForm A W, relFormAt θ c = η :=
  relForm_extension_of_plumbing_of_finrank_aux A hβ hU F hc
    hrank η

/-- A nonzero form on `C c` extends to a nonzero relative form. -/
example [FiniteDimensional ℂ E] [TopologicalSpace B]
    [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)] [∀ b, ConnectedSpace (C b)]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β)
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} {U : Set B} (hU : IsOpen U)
    (F : AtlasFamilyPlumbing A U D) {c : B} (hc : c ∈ U)
    (hrank : ∀ᶠ b in 𝓝 c,
      Module.finrank ℂ (b3_HolForm ℂ (C b)) = Module.finrank ℂ (b3_HolForm ℂ (C c)))
    (η : b3_HolForm ℂ (C c)) (hη : η ≠ 0) :
    ∃ W : Set B, IsOpen W ∧ c ∈ W ∧ ∃ θ : relForm A W, θ ≠ 0 ∧ relFormAt θ c = η := by
  obtain ⟨W, hW, hcW, -, θ, hθ⟩ :=
    relForm_extension_of_plumbing_of_finrank A hβ hU F hc hrank η
  refine ⟨W, hW, hcW, θ, fun h0 ↦ hη ?_, hθ⟩
  rw [← hθ, h0]
  rfl

end HodgeLean.Foundations.Program.HolomorphicRelativeFrames
