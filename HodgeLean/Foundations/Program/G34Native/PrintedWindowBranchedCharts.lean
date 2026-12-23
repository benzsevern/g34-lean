module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedWindowBranchedChartsProofs
public import HodgeLean.Foundations.Program.G34Native.PrintedWindowHurwitzFamily
public import HodgeLean.Foundations.Program.BranchedFamilyCharts

/-! Sheet charts and moving power charts on the printed window totals, and the implication from them
to the chart hypothesis of `printed_window_hurwitz_families_of_charts` and so to
`HasPrintedWindowHurwitzFamilies` and `HasPrintedWindowHolomorphicFamilies`. The inputs, stated here:
`(π, sphere)` is a local homeomorphism off the branch locus of the window total
(`printed_window_sheet_localHomeomorph`), and every point over a branch value lies in a topological
power patch `sphere = positionPoly t j + s² − g_t(s²)` with `g_t` a Lipschitz perturbation
(`printed_window_power_patch`). Everything else here is compiled from those two inputs and the
general statements of `BranchedFamilyCharts.lean`. -/

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.BranchedFamilyCharts

namespace HodgeLean.Foundations.Program.G34Native.PrintedWindowBranchedCharts

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily
  printedCommonWindow printed_common_window_atlas)
open MarkedCompactTotal.MarkedCompactFibreSeam (canonicalPatchParameter)
open MarkedFullBaseGlobalSheet (centreCover)
open PrintedWindowHolomorphicFamily (windowTotal windowProjection windowFibre
  HasPrintedWindowHolomorphicFamilies)
open PrintedWindowHurwitzFamily (positionPoly positionPoly_analyticOnNhd
  HasPrintedWindowHurwitzFamilies printed_window_hurwitz_families_of_charts
  printed_window_holomorphic_families_of_hurwitz)

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)

local notation "F" => printedCommonWindowFamily hcover hmono

/-- **1b input on G34: `(π, sphere)` is a local homeomorphism off the branch locus.** On the window
total over an open `U`, the map `y ↦ (π y, sphere y)` into `U × ℙ¹` is a local homeomorphism at
every point whose sphere value is none of the twenty branch values `positionPoly (π y) j`.
Source: weil-qsqrt3 v1.5, setup preceding Lemma `lem:gm` (checked against source).
The manuscript uses a covering off the branch divisor. In Lean the punctured part of the printed
total is the covering `MarkedFullBaseGlobalSheet.projection` (`hcover`), attached through
`MarkedCompactTotal.attach`. The G32 analogue is `b6a_totalUnramifiedChart_apply`
(`HurwitzFamilyAnalytic*.lean`). -/
theorem printed_window_sheet_localHomeomorph {U : Set (boundary_punctured 17)} (hU : IsOpen U) :
    IsLocalHomeomorphOn
      (fun y : windowTotal hcover hmono U ↦ (windowProjection hcover hmono U y, (F).sphere y.val))
      (unbranchedSet (fun b : U ↦ b.val.val) (windowProjection hcover hmono U)
        (fun y ↦ (F).sphere y.val) positionPoly) :=
  printed_window_sheet_localHomeomorph_aux hcover hmono hU

/-- **1c input on G34: topological power patches.** Every point `y` of the window total over the
branch value `positionPoly (π y) j` lies in a fibred topological chart `Ψ` in which
`sphere = positionPoly t j + s² − g_t(s²)`, `s` the fibre coordinate, with `g_t` `κ`-Lipschitz,
`κ < 1`, `g_t(0) = 0`, continuous in `(t, s)` on `T × ℂ`. On G34, `Ψ` is a filled patch
`MarkedCompactTotal.patchMap a` rescaled by `√r` (`r = radius a.centre`), and
`g_t(s) = (‖s‖ / r) · (positionPoly t j − position a.centre j)` is the tent displacement of the
radial push `b65x_round` (`baseMap_patchMap`, `b65x_tent`; separation `powered_positions_separated`).
Source: `MarkedCompactTotalProofs.baseMap_patchMap`, `b65x_tent`; weil-qsqrt3 v1.5, proof of Lemma
`lem:gm` (§`sec:boundary`, subsection `subsec:twists`), TeX l. 472 (near a branch point a tame cover
is `z ↦ zᵉ`; checked against source) and §`sec:g34`, TeX l. 530 (the reflections have order two, so
`e = 2`; checked against source). -/
theorem printed_window_power_patch {U : Set (boundary_punctured 17)} (hU : IsOpen U)
    (y : windowTotal hcover hmono U) (j : Fin 20)
    (hy : (F).sphere y.val =
      (positionPoly (windowProjection hcover hmono U y).val.val j : OnePoint ℂ)) :
    ∃ (Ψ : OpenPartialHomeomorph (windowTotal hcover hmono U) ((Fin 17 → ℂ) × ℂ))
      (g : (Fin 17 → ℂ) → ℂ → ℂ) (T : Set (Fin 17 → ℂ)) (κ : ℝ),
      y ∈ Ψ.source ∧ IsFibredChart (fun b : U ↦ b.val.val) (windowProjection hcover hmono U) Ψ ∧
      IsOpen T ∧ ContinuousOn (fun q : (Fin 17 → ℂ) × ℂ ↦ g q.1 q.2) (T ×ˢ Set.univ) ∧ κ < 1 ∧
      (∀ t ∈ T, ∀ s₁ s₂ : ℂ, ‖g t s₁ - g t s₂‖ ≤ κ * ‖s₁ - s₂‖) ∧ (∀ t ∈ T, g t 0 = 0) ∧
      ∀ x ∈ Ψ.source, (windowProjection hcover hmono U x).val.val ∈ T ∧
        (F).sphere x.val = ((positionPoly (windowProjection hcover hmono U x).val.val j +
          ((Ψ x).2 ^ 2 - g (windowProjection hcover hmono U x).val.val ((Ψ x).2 ^ 2)) : ℂ) :
            OnePoint ℂ) :=
  printed_window_power_patch_aux hcover hmono hU y j hy

/-- The base coordinate `b ↦ b.val.val` of an open window is an open embedding into `ℂ ^ 17`.
Source: Mathlib `IsOpen.isOpenEmbedding_subtypeVal` (the punctured base is open,
`boundary_punctured`). -/
theorem window_base_isOpenEmbedding {U : Set (boundary_punctured 17)} (hU : IsOpen U) :
    Topology.IsOpenEmbedding (fun b : U ↦ b.val.val) :=
  (boundary_punctured 17).isOpen.isOpenEmbedding_subtypeVal.comp hU.isOpenEmbedding_subtypeVal

/-- The printed sphere map is continuous on every window total.
Source: `TopologicalCoverFamily.continuous_sphere`. -/
theorem window_sphere_continuous (U : Set (boundary_punctured 17)) :
    Continuous fun y : windowTotal hcover hmono U ↦ (F).sphere y.val :=
  (F).continuous_sphere.comp continuous_subtype_val

/-- The branch values along a window total are continuous.
Source: `positionPoly_analyticOnNhd`; `TopologicalCoverFamily.continuous_projection`. -/
theorem window_position_continuous (U : Set (boundary_punctured 17)) (j : Fin 20) :
    Continuous fun y : windowTotal hcover hmono U ↦
      positionPoly ((fun b : U ↦ b.val.val) (windowProjection hcover hmono U y)) j :=
  ((continuous_apply j).comp positionPoly_analyticOnNhd.continuous).comp
    (continuous_subtype_val.comp ((F).continuous_projection.comp continuous_subtype_val))

/-- **1b on G34, inside the chart set.** Every point of a window total off the branch values lies
in a sheet chart (finite or at `∞`) of `printedChartSet`.
Source: `sheetChart_exists`, `infinitySheetChart_exists`, `exists_mem_branchedChartSet_of_sheet`,
`printed_window_sheet_localHomeomorph`. -/
theorem printed_window_sheet_chart_mem {U : Set (boundary_punctured 17)} (hU : IsOpen U)
    (y : windowTotal hcover hmono U)
    (hy : y ∈ unbranchedSet (fun b : U ↦ b.val.val) (windowProjection hcover hmono U)
      (fun y ↦ (F).sphere y.val) positionPoly) :
    ∃ φ ∈ printedChartSet hcover hmono U, y ∈ φ.source ∧
      (IsSheetChart (fun b : U ↦ b.val.val) (windowProjection hcover hmono U)
          (fun y ↦ (F).sphere y.val) φ ∨
        IsInfinitySheetChart (fun b : U ↦ b.val.val) (windowProjection hcover hmono U)
          (fun y ↦ (F).sphere y.val) φ) := by
  have hloc := printed_window_sheet_localHomeomorph hcover hmono hU
  have hβ := window_base_isOpenEmbedding hU
  by_cases hinf : (F).sphere y.val = OnePoint.infty
  · obtain ⟨φ, hyφ, -, hφ⟩ := infinitySheetChart_exists hβ hloc isOpen_univ hy (Set.mem_univ y)
      (by rw [hinf]; exact OnePoint.infty_ne_coe 0)
    exact exists_mem_branchedChartSet_of_sheet (window_sphere_continuous hcover hmono U)
      (window_position_continuous hcover hmono U) (Or.inr hφ) hyφ hy
  · obtain ⟨φ, hyφ, -, hφ⟩ := sheetChart_exists hβ hloc isOpen_univ hy (Set.mem_univ y) hinf
    exact exists_mem_branchedChartSet_of_sheet (window_sphere_continuous hcover hmono U)
      (window_position_continuous hcover hmono U) (Or.inl hφ) hyφ hy

/-- **1c on G34, inside the chart set.** Every point of a window total over the branch value
`positionPoly (π y) j` lies in a moving power chart of exponent `2` of `printedChartSet`.
Source: `movingPowerChart_exists`, `exists_mem_branchedChartSet_of_power`,
`printed_window_power_patch`, `MarkedFullBaseGlobalSheet.position_injective`. -/
theorem printed_window_power_chart_mem {U : Set (boundary_punctured 17)} (hU : IsOpen U)
    (y : windowTotal hcover hmono U) (j : Fin 20)
    (hy : (F).sphere y.val =
      (positionPoly (windowProjection hcover hmono U y).val.val j : OnePoint ℂ)) :
    ∃ φ ∈ printedChartSet hcover hmono U, y ∈ φ.source ∧
      IsMovingPowerChart (fun b : U ↦ b.val.val) (windowProjection hcover hmono U)
        (fun y ↦ (F).sphere y.val) (fun t ↦ positionPoly t j) 2 φ := by
  obtain ⟨Ψ, g, T, κ, hyΨ, hΨ, hT, hg, hκ, hlip, hg0, hσ⟩ :=
    printed_window_power_patch hcover hmono hU y j hy
  obtain ⟨φ, hyφ, -, hφ⟩ := movingPowerChart_exists (β := fun b : U ↦ b.val.val)
    (π := windowProjection hcover hmono U) (σ := fun x ↦ (F).sphere x.val)
    (fun t ↦ positionPoly t j) two_pos Ψ hΨ g hT hg hκ hlip hg0 hσ isOpen_univ
    (Set.mem_univ y) hyΨ
  exact exists_mem_branchedChartSet_of_power (β := fun b : U ↦ b.val.val)
    (π := windowProjection hcover hmono U) (σ := fun x ↦ (F).sphere x.val) (p := positionPoly)
    (window_sphere_continuous hcover hmono U)
    (window_position_continuous hcover hmono U)
    (fun (b : U) i k hik ↦ MarkedFullBaseGlobalSheet.position_injective b.val
      (congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) hik)) two_pos hφ hyφ hy

/-- **Sub-unit 1b on G34 (the 1b row of `PrintedWindowHurwitzFamily.md`, verbatim).** For every
`c` there is an open `V ⊆ W c` containing `c` such that, over every open `U ⊆ V`, every point of
the window total off the twenty branch values lies in a fibred chart whose fibre coordinate is the
printed sphere map or its inverse.
Source: `printed_window_sheet_chart_mem`; `printed_common_window_atlas` (the window is open). -/
theorem printed_window_sheet_charts (c : boundary_punctured 17) :
    ∃ V : Set (boundary_punctured 17), IsOpen V ∧ c ∈ V ∧ V ⊆ printedCommonWindow c ∧
      ∀ U ⊆ V, IsOpen U → ∀ y : windowTotal hcover hmono U,
        (F).sphere y.val ∉ Set.range (fun j ↦
          (positionPoly (windowProjection hcover hmono U y).val.val j : OnePoint ℂ)) →
        ∃ φ : OpenPartialHomeomorph (windowTotal hcover hmono U) ((Fin 17 → ℂ) × ℂ),
          y ∈ φ.source ∧
          (∀ x ∈ φ.source, (φ x).1 = (windowProjection hcover hmono U x).val.val) ∧
          ((∀ x ∈ φ.source, (F).sphere x.val = ((φ x).2 : OnePoint ℂ)) ∨
            ∀ x ∈ φ.source, (F).sphere x.val = b4cov_sphInv ((φ x).2 : OnePoint ℂ)) := by
  refine ⟨printedCommonWindow c, (printed_common_window_atlas hcover hmono c).1,
    ⟨canonicalPatchParameter c, Joined.refl _, rfl⟩, subset_rfl, fun U _ hU y hy ↦ ?_⟩
  obtain ⟨φ, -, hyφ, hφ⟩ := printed_window_sheet_chart_mem hcover hmono hU y
    (fun j h ↦ hy ⟨j, h.symm⟩)
  rcases hφ with h | h
  · exact ⟨φ, hyφ, h.1, Or.inl h.2⟩
  · exact ⟨φ, hyφ, h.1, Or.inr h.2⟩

/-- **Sub-unit 1c on G34 (the 1c row of `PrintedWindowHurwitzFamily.md`, verbatim).** For every
`c` there is an open `V ⊆ W c` containing `c` such that, over every open `U ⊆ V`, every point of
the window total over a branch value `positionPoly (π y) j` lies in a fibred chart with fibre
coordinate `w` and `sphere = positionPoly t j + wⁿ`, `0 < n` (here `n = 2`).
Source: `printed_window_power_chart_mem`; `printed_common_window_atlas` (the window is open). -/
theorem printed_window_power_charts (c : boundary_punctured 17) :
    ∃ V : Set (boundary_punctured 17), IsOpen V ∧ c ∈ V ∧ V ⊆ printedCommonWindow c ∧
      ∀ U ⊆ V, IsOpen U → ∀ (y : windowTotal hcover hmono U) (j : Fin 20),
        (F).sphere y.val =
          (positionPoly (windowProjection hcover hmono U y).val.val j : OnePoint ℂ) →
        ∃ φ : OpenPartialHomeomorph (windowTotal hcover hmono U) ((Fin 17 → ℂ) × ℂ),
          y ∈ φ.source ∧
          (∀ x ∈ φ.source, (φ x).1 = (windowProjection hcover hmono U x).val.val) ∧
          ∃ n : ℕ, 0 < n ∧ ∀ x ∈ φ.source,
            (F).sphere x.val = ((positionPoly (windowProjection hcover hmono U x).val.val j +
              (φ x).2 ^ n : ℂ) : OnePoint ℂ) := by
  refine ⟨printedCommonWindow c, (printed_common_window_atlas hcover hmono c).1,
    ⟨canonicalPatchParameter c, Joined.refl _, rfl⟩, subset_rfl, fun U _ hU y j hy ↦ ?_⟩
  obtain ⟨φ, -, hyφ, hφ⟩ := printed_window_power_chart_mem hcover hmono hU y j hy
  exact ⟨φ, hyφ, hφ.1, 2, two_pos, hφ.2⟩

/-- **1b + 1c assembled: the chart hypothesis of `printed_window_hurwitz_families_of_charts`.**
On every window, `printedChartSet` covers the total, is fibred, has analytic transitions and
holomorphic fibre coordinates, and contains the sheet charts and moving power charts that the
hypothesis asks for.
Source: `branchedChartSet_fibredCharts` (with `f b = (centreCover b).map`,
`GaloisCurveCover.holomorphic_map`, `TopologicalCoverFamily.sphere_fibre`,
`positionPoly_analyticOnNhd`), `printed_window_sheet_chart_mem`, `printed_window_power_chart_mem`. -/
theorem printed_window_branched_charts :
    ∀ c : boundary_punctured 17, ∃ V : Set (boundary_punctured 17),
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
              (φ x).2 ^ n : ℂ) : OnePoint ℂ) := by
  intro c
  refine ⟨printedCommonWindow c, (printed_common_window_atlas hcover hmono c).1,
    ⟨canonicalPatchParameter c, Joined.refl _, rfl⟩, subset_rfl, fun U _ hU ↦ ?_⟩
  obtain ⟨h₂, h₃, h₄⟩ := branchedChartSet_fibredCharts (β := fun b : U ↦ b.val.val)
    (σ := fun x ↦ (F).sphere x.val) (C := fun b : U ↦ (centreCover b.val).C)
    (e := windowFibre hcover hmono U) (fun b : U ↦ (centreCover b.val).map)
    (fun b ↦ (centreCover b.val).holomorphic_map) (fun b x ↦ (F).sphere_fibre b.val x)
    positionPoly (fun u _ ↦ positionPoly_analyticOnNhd u (Set.mem_univ u))
  refine ⟨printedChartSet hcover hmono U, fun x ↦ ?_, h₂, h₃, h₄, fun y hy ↦ ?_,
    fun y j hy ↦ ?_⟩
  · by_cases hx : x ∈ unbranchedSet (fun b : U ↦ b.val.val) (windowProjection hcover hmono U)
        (fun y ↦ (F).sphere y.val) positionPoly
    · obtain ⟨φ, hφ, hxφ, -⟩ := printed_window_sheet_chart_mem hcover hmono hU x hx
      exact ⟨φ, hφ, hxφ⟩
    · simp only [unbranchedSet, Set.mem_setOf_eq, not_forall, not_not] at hx
      obtain ⟨j, hj⟩ := hx
      obtain ⟨φ, hφ, hxφ, -⟩ := printed_window_power_chart_mem hcover hmono hU x j hj
      exact ⟨φ, hφ, hxφ⟩
  · obtain ⟨φ, hφ, hyφ, h⟩ := printed_window_sheet_chart_mem hcover hmono hU y
      (fun j h ↦ hy ⟨j, h.symm⟩)
    rcases h with h | h
    · exact ⟨φ, hφ, hyφ, Or.inl h.2⟩
    · exact ⟨φ, hφ, hyφ, Or.inr h.2⟩
  · obtain ⟨φ, hφ, hyφ, h⟩ := printed_window_power_chart_mem hcover hmono hU y j hy
    exact ⟨φ, hφ, hyφ, 2, two_pos, h.2⟩

/-- **Compiled application: Hurwitz families over windows from the sheet and power charts.**
Source: `printed_window_hurwitz_families_of_charts`, `printed_window_branched_charts`. -/
theorem printed_window_hurwitz_families_of_branched_charts :
    HasPrintedWindowHurwitzFamilies hcover hmono :=
  printed_window_hurwitz_families_of_charts hcover hmono
    (printed_window_branched_charts hcover hmono)

/-- **Compiled application: holomorphic families over windows from the sheet and power charts.**
Source: `printed_window_holomorphic_families_of_hurwitz`,
`printed_window_hurwitz_families_of_branched_charts`. -/
theorem printed_window_holomorphic_families_of_branched_charts :
    HasPrintedWindowHolomorphicFamilies hcover hmono :=
  printed_window_holomorphic_families_of_hurwitz hcover hmono
    (printed_window_hurwitz_families_of_branched_charts hcover hmono)

example (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), IsOpen U ∧ c ∈ U ∧ U ⊆ printedCommonWindow c := by
  obtain ⟨U, hUo, _, hcU, hUW, _⟩ :=
    printed_window_holomorphic_families_of_branched_charts hcover hmono c
  exact ⟨U, hUo, hcU, hUW⟩

end

end HodgeLean.Foundations.Program.G34Native.PrintedWindowBranchedCharts
