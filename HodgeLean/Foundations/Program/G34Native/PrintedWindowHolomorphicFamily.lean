module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedWindowHolomorphicFamilyDefs
public import HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
public import HodgeLean.Foundations.Program.VariationHodgePeriod

/-! Implication from fibred charts on the printed window totals to
`HasPrintedWindowHolomorphicFamilies`, through `holomorphicFamilyAtlas_of_fibredCharts`; and from
unit 1 to the window clauses and the fibred, fibrewise holomorphic charts that units 3 and 4
consume. The fibred charts themselves are not claimed here. -/

public section

noncomputable section

open scoped Manifold ContDiff
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

namespace HodgeLean.Foundations.Program.G34Native.PrintedWindowHolomorphicFamily

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily printedCommonWindow
  printed_common_window_atlas)
open MarkedFullBaseGlobalSheet (centreCover)
open MarkedCompactTotal.MarkedCompactFibreSeam (canonicalPatchParameter)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)

include hcover hmono in
/-- **Non-vacuity of the window clauses.** Inside any open neighbourhood `V` of `c`, the printed
common window contains an open simply connected neighbourhood of `c`.
Source: `printed_common_window_atlas` (the window is open);
`d1per_exists_simplyConnected_nhds` (preimages of small balls under a chart). -/
theorem printed_window_simplyConnected (c : boundary_punctured 17)
    {V : Set (boundary_punctured 17)} (hV : IsOpen V) (hcV : c ∈ V) :
    ∃ U : Set (boundary_punctured 17), IsOpen U ∧ IsSimplyConnected U ∧ c ∈ U ∧
      U ⊆ V ∩ printedCommonWindow c := by
  have hW : IsOpen (printedCommonWindow c) := (printed_common_window_atlas hcover hmono c).1
  have hcW : c ∈ printedCommonWindow c := ⟨canonicalPatchParameter c, Joined.refl _, rfl⟩
  obtain ⟨U, hUo, hUs, hcU, hUV⟩ :=
    d1per_exists_simplyConnected_nhds (E := Fin 17 → ℂ) (hV.inter hW) ⟨hcV, hcW⟩
  exact ⟨U, hUo, hUs, hcU, hUV⟩

example (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), IsOpen U ∧ IsSimplyConnected U ∧ c ∈ U ∧
      U ⊆ printedCommonWindow c := by
  obtain ⟨U, hUo, hUs, hcU, hUV⟩ :=
    printed_window_simplyConnected hcover hmono c isOpen_univ (Set.mem_univ c)
  exact ⟨U, hUo, hUs, hcU, fun _ hb ↦ (hUV hb).2⟩

/-- **The G34 instance of the gluing.** If every `c` has an open neighbourhood `V ⊆ W c` such that
the window total over every open `U ⊆ V` has a covering family of fibred charts with analytic
transitions and holomorphic coordinates on the printed fibres, then
`HasPrintedWindowHolomorphicFamilies` holds. Source: `holomorphicFamilyAtlas_of_fibredCharts`,
`printed_window_simplyConnected`; Kodaira, *Complex Manifolds and Deformation of Complex
Structures*, §2.1; weil-qsqrt3 v1.5, Lemma 8.2 (§8.1, TeX l. 475). -/
theorem printed_window_holomorphic_families_of_charts
    (hcharts : ∀ c : boundary_punctured 17, ∃ V : Set (boundary_punctured 17),
      IsOpen V ∧ c ∈ V ∧ V ⊆ printedCommonWindow c ∧
      ∀ U ⊆ V, IsOpen U → ∃ 𝒜 : Set (OpenPartialHomeomorph (windowTotal hcover hmono U)
          ((Fin 17 → ℂ) × ℂ)),
        (∀ x, ∃ φ ∈ 𝒜, x ∈ φ.source) ∧
        (∀ φ ∈ 𝒜, ∀ y ∈ φ.source, (φ y).1 = (windowProjection hcover hmono U y).val.val) ∧
        (∀ φ ∈ 𝒜, ∀ ψ ∈ 𝒜, ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source) ∧
        ∀ φ ∈ 𝒜, ∀ b : U, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun x : (centreCover b.val).C ↦ (φ (windowFibre hcover hmono U b x).val).2)
          {x | (windowFibre hcover hmono U b x).val ∈ φ.source}) :
    HasPrintedWindowHolomorphicFamilies hcover hmono := by
  intro c
  obtain ⟨V, hVo, hcV, hVW, h⟩ := hcharts c
  obtain ⟨U, hUo, hUs, hcU, hUV⟩ := printed_window_simplyConnected hcover hmono c hVo hcV
  obtain ⟨𝒜, h₁, h₂, h₃, h₄⟩ := h U (fun _ hb ↦ (hUV hb).1) hUo
  obtain ⟨A, _⟩ := holomorphicFamilyAtlas_of_fibredCharts (Fin 17 → ℂ)
    (fun b : U ↦ b.val.val) (windowProjection hcover hmono U)
    (fun b : U ↦ (centreCover b.val).C) (windowFibre hcover hmono U) 𝒜 h₁ h₂ h₃ h₄
  exact ⟨U, hUo, hUs, hcU, fun _ hb ↦ (hUV hb).2, ⟨A⟩⟩

/-- **Application toward units 3 and 4.** Unit 1 gives, for every `c`, the window clauses of
`HasLocalHolomorphicPeriodForms` (`MarkedFullBasePeriodKernelMatricesDefs.lean`) together with a
holomorphic family atlas `A` on the window total (its fields `A.chart` and `A.manifold` are the
instance arguments of `b63e_loop_period_analytic`, and `A.holomorphic_fibre` is its hypothesis
`hincl`), and, at every point of every printed fibre `C_b` over the window, a chart `φ` of `A`
whose first component is the base coordinate (the hypothesis `hA`) and whose second component
restricts to a holomorphic coordinate on `C_b` (the coordinate in which `b63e_relForm` writes a
relative form, and in which unit 3 asks for holomorphic coefficients, for every `φ` in the atlas).
Source: `HolomorphicFamilyAtlas.chartAt_fibred`,
`HolomorphicFamilyAtlas.fibreCoordinate_contMDiffOn`. -/
theorem printed_window_fibre_charts (h : HasPrintedWindowHolomorphicFamilies hcover hmono)
    (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), IsOpen U ∧ IsSimplyConnected U ∧ c ∈ U ∧
      U ⊆ printedCommonWindow c ∧
      ∃ A : HolomorphicFamilyAtlas (Fin 17 → ℂ) (fun b : U ↦ b.val.val)
          (windowProjection hcover hmono U) (fun b : U ↦ (centreCover b.val).C)
          (windowFibre hcover hmono U),
        ∀ (b : U) (z : (centreCover b.val).C),
          ∃ φ ∈ A.chart.atlas, (windowFibre hcover hmono U b z).val ∈ φ.source ∧
            (∀ y ∈ φ.source, (φ y).1 = (windowProjection hcover hmono U y).val.val) ∧
            ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
              (fun x : (centreCover b.val).C ↦ (φ (windowFibre hcover hmono U b x).val).2)
              {x | (windowFibre hcover hmono U b x).val ∈ φ.source} := by
  obtain ⟨U, hUo, hUs, hcU, hUW, ⟨A⟩⟩ := h c
  refine ⟨U, hUo, hUs, hcU, hUW, A, fun b z ↦ ?_⟩
  obtain ⟨hφ, hmem, hfib⟩ := A.chartAt_fibred (windowFibre hcover hmono U b z).val
  exact ⟨_, hφ, hmem, hfib, A.fibreCoordinate_contMDiffOn b hφ⟩

example (h : HasPrintedWindowHolomorphicFamilies hcover hmono) (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), IsOpen U ∧ IsSimplyConnected U ∧ c ∈ U ∧
      U ⊆ printedCommonWindow c := by
  obtain ⟨U, hUo, hUs, hcU, hUW, _⟩ := printed_window_fibre_charts hcover hmono h c
  exact ⟨U, hUo, hUs, hcU, hUW⟩

end

end HodgeLean.Foundations.Program.G34Native.PrintedWindowHolomorphicFamily
