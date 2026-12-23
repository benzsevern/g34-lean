module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedWindowHurwitzFamilyDefs
public import HodgeLean.Foundations.Program.G34Native.PrintedWindowHolomorphicFamily
public import HodgeLean.Foundations.Program.HurwitzFamilyAtlas

/-! Implication from sheet charts and moving power charts on the printed window totals to
`HasPrintedWindowHurwitzFamilies`, through `hurwitzFamilyAtlas_of_charts`; from
`HasPrintedWindowHurwitzFamilies` to `HasPrintedWindowHolomorphicFamilies`; and from unit i.1 to the
local inputs of unit i.2 on G34 (outer regions of `C_c`, branch shifts, moving power charts). The
charts themselves are not claimed here. -/

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas

namespace HodgeLean.Foundations.Program.G34Native.PrintedWindowHurwitzFamily

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily
  printedCommonWindow)
open MarkedFullBaseGlobalSheet (centreCover)
open PrintedWindowHolomorphicFamily (windowTotal windowProjection windowFibre
  HasPrintedWindowHolomorphicFamilies printed_window_simplyConnected)

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)

local notation "F" => printedCommonWindowFamily hcover hmono

/-- **The G34 instance of unit i.1, from the charts of sub-units 1b and 1c.** If every `c` has an
open neighbourhood `V ⊆ W c` such that the window total over every open `U ⊆ V` has a covering
family of fibred charts with analytic transitions and holomorphic coordinates on the printed fibres
(the hypotheses of `printed_window_holomorphic_families_of_charts`), containing a sheet chart at
every point off the twenty branch values, in which the printed sphere map is the fibre coordinate or
its inverse (1b), and a moving power chart at every point over a branch value `positionPoly b j`, in
which the sphere map is `positionPoly b j + w ^ n` (1c), then `HasPrintedWindowHurwitzFamilies`
holds. Source: `hurwitzFamilyAtlas_of_charts`, `printed_window_simplyConnected`,
`positionPoly_analyticOnNhd`, `MarkedFullBaseGlobalSheet.position_injective`,
`TopologicalCoverFamily.sphere_fibre`; Fulton, Ann. of Math. 90 (1969), 542–575 (citation not
checked against the text); Forster, *Lectures on Riemann Surfaces*, GTM 81 (1981), §2 Thm 2.1, §§4,
8 (citation not checked against the text). -/
theorem printed_window_hurwitz_families_of_charts
    (hcharts : ∀ c : boundary_punctured 17, ∃ V : Set (boundary_punctured 17),
      IsOpen V ∧ c ∈ V ∧ V ⊆ printedCommonWindow c ∧
      ∀ U ⊆ V, IsOpen U → ∃ 𝒜 : Set (OpenPartialHomeomorph (windowTotal hcover hmono U)
          ((Fin 17 → ℂ) × ℂ)),
        (∀ x, ∃ φ ∈ 𝒜, x ∈ φ.source) ∧
        (∀ φ ∈ 𝒜, ∀ y ∈ φ.source, (φ y).1 = (windowProjection hcover hmono U y).val.val) ∧
        (∀ φ ∈ 𝒜, ∀ ψ ∈ 𝒜, ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source) ∧
        (∀ φ ∈ 𝒜, ∀ b : U, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun x : (centreCover b.val).C ↦ (φ (windowFibre hcover hmono U b x).val).2)
          {x | (windowFibre hcover hmono U b x).val ∈ φ.source}) ∧
        (∀ y : windowTotal hcover hmono U, (F).sphere y.val ∉ Set.range (fun j ↦
            (positionPoly (windowProjection hcover hmono U y).val.val j : OnePoint ℂ)) →
          ∃ φ ∈ 𝒜, y ∈ φ.source ∧
            ((∀ x ∈ φ.source, (F).sphere x.val = ((φ x).2 : OnePoint ℂ)) ∨
              ∀ x ∈ φ.source, (F).sphere x.val = b4cov_sphInv ((φ x).2 : OnePoint ℂ))) ∧
        ∀ (y : windowTotal hcover hmono U) (j : Fin 20),
          (F).sphere y.val =
            (positionPoly (windowProjection hcover hmono U y).val.val j : OnePoint ℂ) →
          ∃ φ ∈ 𝒜, y ∈ φ.source ∧ ∃ n : ℕ, 0 < n ∧ ∀ x ∈ φ.source,
            (F).sphere x.val = ((positionPoly (windowProjection hcover hmono U x).val.val j +
              (φ x).2 ^ n : ℂ) : OnePoint ℂ)) :
    HasPrintedWindowHurwitzFamilies hcover hmono := by
  intro c
  obtain ⟨V, hVo, hcV, hVW, h⟩ := hcharts c
  obtain ⟨U, hUo, hUs, hcU, hUV⟩ := printed_window_simplyConnected hcover hmono c hVo hcV
  obtain ⟨𝒜, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h U (fun _ hb ↦ (hUV hb).1) hUo
  obtain ⟨A, _⟩ := hurwitzFamilyAtlas_of_charts (Fin 17 → ℂ)
    (fun b : U ↦ b.val.val) (windowProjection hcover hmono U)
    (fun b : U ↦ (centreCover b.val).C) (windowFibre hcover hmono U) 20
    (fun b : U ↦ (centreCover b.val).map) (fun y ↦ (F).sphere y.val) positionPoly 𝒜 h₁ h₂ h₃ h₄
    (fun u _ ↦ positionPoly_analyticOnNhd u (Set.mem_univ u))
    (fun b i j hij ↦ MarkedFullBaseGlobalSheet.position_injective b.val
      (congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) hij))
    (fun b x ↦ (F).sphere_fibre b.val x) h₅ h₆
  exact ⟨U, hUo, hUs, hcU, fun _ hb ↦ (hUV hb).2, ⟨A⟩⟩

/-- **A Hurwitz family atlas gives a holomorphic family atlas**: forgetting the sphere map and the
branch positions of a Hurwitz family atlas leaves a holomorphic family atlas on the same window.
Source: `HurwitzFamilyAtlas.toHolomorphicFamilyAtlas`. -/
theorem printed_window_holomorphic_families_of_hurwitz
    (h : HasPrintedWindowHurwitzFamilies hcover hmono) :
    HasPrintedWindowHolomorphicFamilies hcover hmono := by
  intro c
  obtain ⟨U, hUo, hUs, hcU, hUW, ⟨A⟩⟩ := h c
  exact ⟨U, hUo, hUs, hcU, hUW, ⟨A.toHolomorphicFamilyAtlas⟩⟩

example (h : HasPrintedWindowHurwitzFamilies hcover hmono) (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), IsOpen U ∧ c ∈ U ∧ U ⊆ printedCommonWindow c := by
  obtain ⟨U, hUo, _, hcU, hUW, _⟩ := printed_window_holomorphic_families_of_hurwitz hcover hmono h c
  exact ⟨U, hUo, hcU, hUW⟩

/-- **Application toward unit i.2 on G34.** From unit i.1, every `c` has a window `U` with the
clauses of `HasLocalHolomorphicPeriodForms` and a Hurwitz family atlas `A` on the window total such
that: for `0 ≤ ρ` the outer region of `C_c = centreCover c` (outside the closed `ρ`-discs about the
twenty branch values `position c j`) is open and `(centreCover c).map` is locally injective on it;
every branch shift `ε_j u = positionPoly u j − position c j` is analytic on `ℂ ^ 17` and vanishes
at `c`; and every point of the window total over a branch value lies in a fibred chart of `A` with
holomorphic fibre coordinate `w` and sphere map `position c j + ε_j + w ^ n`, `0 < n` (the
gluing relation of `rf4_Plumbing`).
Source: `HurwitzFamilyAtlas.outerRegion_isOpen_injOn`, `HurwitzFamilyAtlas.moving_power_chart`,
`positionPoly_analyticOnNhd`. -/
theorem printed_window_plumbing_inputs (h : HasPrintedWindowHurwitzFamilies hcover hmono)
    (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), IsOpen U ∧ IsSimplyConnected U ∧ ∃ hc : c ∈ U,
      U ⊆ printedCommonWindow c ∧
      ∃ A : HurwitzFamilyAtlas (Fin 17 → ℂ) (fun b : U ↦ b.val.val)
          (windowProjection hcover hmono U) (fun b : U ↦ (centreCover b.val).C)
          (windowFibre hcover hmono U) 20 (fun b : U ↦ (centreCover b.val).map)
          (fun y : windowTotal hcover hmono U ↦ (F).sphere y.val) positionPoly,
        (∀ ρ : ℝ, 0 ≤ ρ →
          IsOpen (outerRegion (fun b : U ↦ (centreCover b.val).map)
            (fun b : U ↦ positionPoly b.val.val) ⟨c, hc⟩ ρ) ∧
          ∀ x ∈ outerRegion (fun b : U ↦ (centreCover b.val).map)
              (fun b : U ↦ positionPoly b.val.val) ⟨c, hc⟩ ρ,
            ∃ s ∈ 𝓝 x, Set.InjOn (centreCover c).map s) ∧
        (∀ j : Fin 20, AnalyticOnNhd ℂ
          (fun u ↦ positionPoly u j - MarkedFullBaseChart.position c j) Set.univ ∧
          positionPoly c.val j - MarkedFullBaseChart.position c j = 0) ∧
        ∀ (y : windowTotal hcover hmono U) (j : Fin 20),
          (F).sphere y.val =
            (positionPoly (windowProjection hcover hmono U y).val.val j : OnePoint ℂ) →
          ∃ φ ∈ A.chart.atlas, y ∈ φ.source ∧
            (∀ x ∈ φ.source, (φ x).1 = (windowProjection hcover hmono U x).val.val) ∧
            (∀ b : U, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
              (fun x : (centreCover b.val).C ↦ (φ (windowFibre hcover hmono U b x).val).2)
              {x | (windowFibre hcover hmono U b x).val ∈ φ.source}) ∧
            ∃ n : ℕ, 0 < n ∧ ∀ x ∈ φ.source,
              (F).sphere x.val = ((MarkedFullBaseChart.position c j +
                (positionPoly (windowProjection hcover hmono U x).val.val j -
                  MarkedFullBaseChart.position c j) + (φ x).2 ^ n : ℂ) : OnePoint ℂ) := by
  obtain ⟨U, hUo, hUs, hcU, hUW, ⟨A⟩⟩ := h c
  refine ⟨U, hUo, hUs, hcU, hUW, A, fun ρ hρ ↦ A.outerRegion_isOpen_injOn ⟨c, hcU⟩ hρ,
    fun j ↦ ⟨fun u _ ↦ ?_, sub_self _⟩, fun y j hy ↦ A.moving_power_chart ⟨c, hcU⟩ y j hy⟩
  have hp := positionPoly_analyticOnNhd u (Set.mem_univ u)
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 20 ↦ ℂ) j).analyticAt _
    |>.comp hp).sub analyticAt_const

example (h : HasPrintedWindowHurwitzFamilies hcover hmono) (c : boundary_punctured 17)
    (j : Fin 20) :
    ∃ U : Set (boundary_punctured 17), c ∈ U ∧
      AnalyticAt ℂ (fun u ↦ positionPoly u j - MarkedFullBaseChart.position c j) c.val := by
  obtain ⟨U, _, _, hc, _, _, _, hε, _⟩ := printed_window_plumbing_inputs hcover hmono h c
  exact ⟨U, hc, (hε j).1 c.val (Set.mem_univ _)⟩

end

end HodgeLean.Foundations.Program.G34Native.PrintedWindowHurwitzFamily
