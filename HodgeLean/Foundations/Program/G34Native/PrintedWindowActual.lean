module

public import HodgeLean.Foundations.Program.G34Native.PrintedWindowBranchedCharts
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy
public import HodgeLean.Foundations.Program.G34Native.PrintedWindowPeriodForms
public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowWalks

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.PrintedWindowActual

open MarkedCompactTotal (printedCommonWindow printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover)
open PrintedWindowHolomorphicFamily (windowTotal windowProjection windowFibre)
open PrintedWindowHurwitzFamily
open PrintedWindowBranchedCharts (printedChartSet)
open PrintedWindowPeriodForms
open MarkedFullBaseAmbientHolomorphic (HasLocalPeriodKernelMatrices)
open MarkedPrintedBaseComparison (fullBasePeriods fullBaseIndex)
open BranchedFamilyCharts HodgeLean.Foundations.Library.Families

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "actualWalks" => printedCommonWindow_hasWalks actualCover actualMonodromy
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

set_option maxHeartbeats 400000 in
/-- The sheet and quadratic patch charts on the actual printed windows form a fibred atlas.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5 §3.1, §8.1, proof of Lemma 8.1, §9 and Appendix A (checked against source). -/
theorem printed_window_hcharts_actual :
    ∀ c : boundary_punctured 17, ∃ V : Set (boundary_punctured 17),
      IsOpen V ∧ c ∈ V ∧ V ⊆ printedCommonWindow c ∧
      ∀ U ⊆ V, IsOpen U → ∃ 𝒜 : Set (OpenPartialHomeomorph (windowTotal actualCover actualMonodromy U)
          ((Fin 17 → ℂ) × ℂ)),
        (∀ x, ∃ φ ∈ 𝒜, x ∈ φ.source) ∧
        (∀ φ ∈ 𝒜, ∀ y ∈ φ.source, (φ y).1 = (windowProjection actualCover actualMonodromy U y).val.val) ∧
        (∀ φ ∈ 𝒜, ∀ ψ ∈ 𝒜, ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source) ∧
        (∀ φ ∈ 𝒜, ∀ b : U, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun x : (centreCover b.val).C ↦ (φ (windowFibre actualCover actualMonodromy U b x).val).2)
          {x | (windowFibre actualCover actualMonodromy U b x).val ∈ φ.source}) ∧
        (∀ y : windowTotal actualCover actualMonodromy U, (F).sphere y.val ∉ Set.range (fun j ↦
            (positionPoly (windowProjection actualCover actualMonodromy U y).val.val j : OnePoint ℂ)) →
          ∃ φ ∈ 𝒜, y ∈ φ.source ∧
            ((∀ x ∈ φ.source, (F).sphere x.val = ((φ x).2 : OnePoint ℂ)) ∨
              ∀ x ∈ φ.source, (F).sphere x.val = b4cov_sphInv ((φ x).2 : OnePoint ℂ))) ∧
        ∀ (y : windowTotal actualCover actualMonodromy U) (j : Fin 20),
          (F).sphere y.val =
            (positionPoly (windowProjection actualCover actualMonodromy U y).val.val j : OnePoint ℂ) →
          ∃ φ ∈ 𝒜, y ∈ φ.source ∧ ∃ n : ℕ, 0 < n ∧ ∀ x ∈ φ.source,
            (F).sphere x.val = ((positionPoly (windowProjection actualCover actualMonodromy U x).val.val j +
              (φ x).2 ^ n : ℂ) : OnePoint ℂ) :=
  PrintedWindowBranchedCharts.printed_window_branched_charts actualCover actualMonodromy

/-- A quadratic chart at an actual branch point belongs to the compatible printed chart set.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5 §3.1, §8.1, proof of Lemma 8.1, §9 and Appendix A (checked against source);
`printed_window_power_chart_mem` supplies the chart in the affine sphere coordinate. -/
theorem printed_window_branch_patch_chart_actual
    {U : Set (boundary_punctured 17)} (hU : IsOpen U)
    (y : windowTotal actualCover actualMonodromy U) (j : Fin 20)
    (hy : (F).sphere y.val =
      (positionPoly (windowProjection actualCover actualMonodromy U y).val.val j : OnePoint ℂ)) :
    ∃ φ ∈ printedChartSet actualCover actualMonodromy U, y ∈ φ.source ∧
      IsMovingPowerChart (fun b : U ↦ b.val.val) (windowProjection actualCover actualMonodromy U)
        (fun y ↦ (F).sphere y.val) (fun t ↦ positionPoly t j) 2 φ :=
  PrintedWindowBranchedCharts.printed_window_power_chart_mem actualCover actualMonodromy hU y j hy

/-- The Hurwitz family atlas for the actual printed cover.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5 §3.1, §8.1, proof of Lemma 8.1, §9 and Appendix A (checked against source);
`printed_window_hurwitz_families_of_charts` applied to `printed_window_hcharts_actual`. -/
theorem printed_window_hurwitz_families_actual :
    HasPrintedWindowHurwitzFamilies actualCover actualMonodromy :=
  printed_window_hurwitz_families_of_charts actualCover actualMonodromy printed_window_hcharts_actual

/-- The period-kernel matrices for the actual printed cover.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5 §8.1, Lemma 8.2, §8.2, §9 and Appendix A (checked against source);
`full_base_period_kernel_matrices_of_hurwitz`. -/
theorem full_base_period_kernel_matrices_actual :
    HasLocalPeriodKernelMatrices actualCover actualMonodromy actualWalks :=
  full_base_period_kernel_matrices_of_hurwitz actualCover actualMonodromy actualWalks
    printed_window_hurwitz_families_actual

/-- The ambient holomorphic filtration for the actual printed cover.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5 §8.1, Lemma 8.2, §8.2, §9 and Appendix A (checked against source);
`full_base_ambient_holomorphic_of_hurwitz`. -/
theorem full_base_ambient_holomorphic_actual :
    (fullBasePeriods actualCover actualMonodromy actualWalks).IsHolomorphicSubbundle
      (Fin 17 → ℂ) (CommonPrymVariation.filtration fullBaseIndex) :=
  full_base_ambient_holomorphic_of_hurwitz actualCover actualMonodromy actualWalks
    printed_window_hurwitz_families_actual

#print axioms printed_window_hcharts_actual
#print axioms printed_window_branch_patch_chart_actual
#print axioms printed_window_hurwitz_families_actual
#print axioms full_base_period_kernel_matrices_actual
#print axioms full_base_ambient_holomorphic_actual

end HodgeLean.Foundations.Program.G34Native.PrintedWindowActual
