module

public import HodgeLean.Foundations.Library.LocalSystem.DualRestrictionComp
public import HodgeLean.Foundations.Program.G34Native.CohomologyContinuation
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymDualRestrictionChecks

@[expose] public section

/-!
# The Prym part of the family's first cohomology (Leray chain S, unit G1): definitions

- `geoCohomology` is `L_geo`: the cohomology continuation of unit L2 at the full-base family,
  `D = MarkedFullBaseGlobalSheet.centreCover`, `P b = periodMark (D b)`,
  `move = compactMove (printedCommonWindowFamily hcover hmono) walks`, laws
  `compactMove_continuation_laws`; fibre `H¹((D b).C; ℚ)`, transport the pullback along the inverse
  move. These are exactly the data of `fullBasePeriods`.
- `geoDualMark` is `μ_b = cohomologyContinuationDualMark`, `α ↦ h1DualMark α ∘ₗ P_b⁻¹`, typed into
  the rational dual of `fullBasePeriods`; `geoDualMark_transport` is its flatness (unit L2).
- `prymCohomology` is `L_geo^Prym`: the quotient of `L_geo` by the kernels of `ρ_b ∘ μ_b`, where
  `ρ_b` restricts along `e_b = prymInclusion b` (the saturation mark into the compact-curve periods).
  `prymCohomologyMk` is the projection, `prymCohomologyMap` the induced map to the dual Prym periods.

The local systems are built from the family data alone; no `d1_PolarizedVHS` and no slit pin
enters, so no `(b2b_vhs ..).L` term is mixed with `b2b_dualLocalSystem` here.
-/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.PrymCohomology

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBasePeriods)
open MarkedFullBasePrymTransport (periods)
open MarkedFullBasePrymDualRestriction (prymInclusion prymInclusion_joint)

/-- `L_geo`: the rational first cohomology of the compact curves of the full-base family, with
transport the pullback along the inverse compact move.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, l.465–469 (the local
system of the family, checked against source); `cohomologyContinuation` (unit L2). -/
def geoCohomology
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    d1_LocalSystem (boundary_punctured 17) :=
  let F := printedCommonWindowFamily hcover hmono
  let laws := compactMove_continuation_laws F walks
  cohomologyContinuation MarkedFullBaseGlobalSheet.centreCover
    (fun b ↦ CommonPrymVariation.periodMark (MarkedFullBaseGlobalSheet.centreCover b))
    (@compactMove F walks) laws.1 (fun p q z ↦ laws.2.1 p q z)

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) :
    (geoCohomology hcover hmono walks).fiber b =
      AlgebraicTopology.Singular.Cohomology ℚ
        (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1 := rfl

/-- `μ_b`: a class of `H¹((D b).C; ℚ)` read as a rational functional on the compact-curve period
lattice, `α ↦ h1DualMark α ∘ₗ (periodMark (D b))⁻¹`.
Source: `cohomologyContinuationDualMark` (unit L2); Hatcher, *Algebraic Topology* (2002), §3.1,
Theorem 3.2 (universal coefficients, citation not checked against the text). -/
def geoDualMark
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) :
    (geoCohomology hcover hmono walks).fiber b ≃ₗ[ℚ]
      b2b_dual ((fullBasePeriods hcover hmono walks).fiber b) :=
  let F := printedCommonWindowFamily hcover hmono
  let laws := compactMove_continuation_laws F walks
  cohomologyContinuationDualMark MarkedFullBaseGlobalSheet.centreCover
    (fun b ↦ CommonPrymVariation.periodMark (MarkedFullBaseGlobalSheet.centreCover b))
    (@compactMove F walks) laws.1 (fun p q z ↦ laws.2.1 p q z) b

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (α : (geoCohomology hcover hmono walks).fiber b)
    (x : (fullBasePeriods hcover hmono walks).fiber b) :
    geoDualMark hcover hmono walks b α x =
      HodgeLean.Foundations.Library.Topology.h1DualMark
        (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) α
        ((CommonPrymVariation.periodMark (MarkedFullBaseGlobalSheet.centreCover b)).symm x) :=
  rfl

/-- Flatness of `μ`: it carries the transport of `L_geo` to the contragredient transport of the
dual compact-curve periods.
Source: `cohomologyContinuation_dualIso` (unit L2). -/
theorem geoDualMark_transport
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    {b c : boundary_punctured 17} (γ : Path.Homotopic.Quotient b c)
    (α : (geoCohomology hcover hmono walks).fiber b) :
    geoDualMark hcover hmono walks c ((geoCohomology hcover hmono walks).transport γ α) =
      (b2b_dualLocalSystem (fullBasePeriods hcover hmono walks)).transport γ
        (geoDualMark hcover hmono walks b α) :=
  let F := printedCommonWindowFamily hcover hmono
  let laws := compactMove_continuation_laws F walks
  cohomologyContinuation_dualIso MarkedFullBaseGlobalSheet.centreCover
    (fun b ↦ CommonPrymVariation.periodMark (MarkedFullBaseGlobalSheet.centreCover b))
    (@compactMove F walks) laws.1 (fun p q z ↦ laws.2.1 p q z) γ α

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (α : (geoCohomology hcover hmono walks).fiber b) :
    geoDualMark hcover hmono walks b
        ((geoCohomology hcover hmono walks).transport (Path.Homotopic.Quotient.refl b) α) =
      (b2b_dualLocalSystem (fullBasePeriods hcover hmono walks)).transport
        (Path.Homotopic.Quotient.refl b) (geoDualMark hcover hmono walks b α) :=
  geoDualMark_transport hcover hmono walks _ α

/-- `L_geo^Prym`: the quotient of `L_geo` by the kernels of `α ↦ (μ_b α) ∘ e_b`, with
`e_b = prymInclusion b` the Prym periods inside the compact-curve periods. Source: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §8.1, l.465–469, Lemma `lem:gm` (the paper fixes the Prym local system and
its pullback monodromy, checked against source; it gives no fibre formula, and the quotient form
used here is the universal-coefficient reading); `dualRestrictionQuotient`. -/
def prymCohomology
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    d1_LocalSystem (boundary_punctured 17) :=
  dualRestrictionQuotient (fullBasePeriods hcover hmono walks) (periods hcover hmono walks)
    (prymInclusion hcover hmono walks) (fun γ x => (prymInclusion_joint hcover hmono walks).1 γ x)
    (geoCohomology hcover hmono walks) (geoDualMark hcover hmono walks)
    (fun γ α => geoDualMark_transport hcover hmono walks γ α)

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    d1_LocalSystem (boundary_punctured 17) :=
  prymCohomology hcover hmono walks

/-- The projection `L_geo → L_geo^Prym` on the fibre at `b`.
Source: `dualRestrictionQuotientMk`. -/
def prymCohomologyMk
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) :
    (geoCohomology hcover hmono walks).fiber b →ₗ[ℚ] (prymCohomology hcover hmono walks).fiber b :=
  dualRestrictionQuotientMk (fullBasePeriods hcover hmono walks) (periods hcover hmono walks)
    (prymInclusion hcover hmono walks) (fun γ x => (prymInclusion_joint hcover hmono walks).1 γ x)
    (geoCohomology hcover hmono walks) (geoDualMark hcover hmono walks)
    (fun γ α => geoDualMark_transport hcover hmono walks γ α) b

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) :
    (geoCohomology hcover hmono walks).fiber b →ₗ[ℚ] (prymCohomology hcover hmono walks).fiber b :=
  prymCohomologyMk hcover hmono walks b

/-- `Ψ_b`: the map induced on `L_geo^Prym` by `α ↦ (μ_b α) ∘ e_b`, into the rational dual of the
Prym period fibre.
Source: `dualRestrictionQuotientMap`. -/
def prymCohomologyMap
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) :
    (prymCohomology hcover hmono walks).fiber b →ₗ[ℚ] b2b_dual ((periods hcover hmono walks).fiber b) :=
  dualRestrictionQuotientMap (fullBasePeriods hcover hmono walks) (periods hcover hmono walks)
    (prymInclusion hcover hmono walks) (fun γ x => (prymInclusion_joint hcover hmono walks).1 γ x)
    (geoCohomology hcover hmono walks) (geoDualMark hcover hmono walks)
    (fun γ α => geoDualMark_transport hcover hmono walks γ α) b

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) :
    (prymCohomology hcover hmono walks).fiber b →ₗ[ℚ]
      (b2b_dualLocalSystem (periods hcover hmono walks)).fiber b :=
  prymCohomologyMap hcover hmono walks b

end HodgeLean.Foundations.Program.G34Native.PrymCohomology
