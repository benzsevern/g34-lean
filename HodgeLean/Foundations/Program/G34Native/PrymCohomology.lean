module

public import HodgeLean.Foundations.Program.G34Native.PrymCohomologyProofs

@[expose] public section

/-!
# The Prym part of the family's first cohomology is flatly dual to the Prym periods (unit G1)

`prymCohomology_iso`: the map `Ψ_b : L_geo^Prym_b → Hom_ℤ(H_b, ℚ)` induced by
`α ↦ h1DualMark α ∘ₗ P_b⁻¹ ∘ e_b` is bijective on every fibre and commutes with transport, where
`L_geo` is the rational first cohomology of the compact curves of the full-base family (unit L2 at
`centreCover`, `compactMove`), `H = MarkedFullBasePrymTransport.periods` and `e_b` the saturation
mark into the compact-curve periods. `prymCohomology_iso_apply` is the fibre formula. Together they
give a flat isomorphism `prymCohomology ≅ b2b_dualLocalSystem H`, stated fibrewise;
`PrymCohomologyChecks.prymCohomology_iso_contract` packages it as fibrewise linear equivalences.

Scope: implication from the three inputs `hcover`, `hmono`, `walks` of the family. Not claimed here:
the meridian value of the transport (unit G2), a VHS transfer (unit L4), a new slit pin or Top's
`hdual` (units G3, G4), any identification with `Hom_{K[G]}(V_σ, R¹a_*K)` (unit G6) or with `R¹a_*ℚ`
as a sheaf. No pin and no `d1_PolarizedVHS` enters.
-/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.PrymCohomology

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBasePeriods)
open MarkedFullBasePrymTransport (periods saturationMark)

/-- **Fibre formula of `Ψ`.** The class of `α ∈ H¹((D b).C; ℚ)` is sent to the functional
`x ↦ h1DualMark α (P_b⁻¹ (e_b x))` on the Prym period fibre (`[α] ↦ (μ_b α) ∘ P_b⁻¹ ∘ e_b`). Source:
G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, l.465–469, Lemma `lem:gm` (the paper fixes the Prym local
system and its pullback monodromy, checked against source; it gives no fibre formula, and the
quotient form used here is the universal-coefficient reading); `dualRestrictionQuotientMap_mk`,
`cohomologyContinuationDualMark_apply`. -/
theorem prymCohomology_iso_apply
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (α : (geoCohomology hcover hmono walks).fiber b)
    (x : (periods hcover hmono walks).fiber b) :
    prymCohomologyMap hcover hmono walks b (prymCohomologyMk hcover hmono walks b α) x =
      HodgeLean.Foundations.Library.Topology.h1DualMark
        (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) α
        ((CommonPrymVariation.periodMark (MarkedFullBaseGlobalSheet.centreCover b)).symm
          (saturationMark hcover hmono walks b x : (fullBasePeriods hcover hmono walks).fiber b)) :=
  prymCohomology_iso_apply_aux hcover hmono walks b α x

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (x : (periods hcover hmono walks).fiber b) :
    prymCohomologyMap hcover hmono walks b (prymCohomologyMk hcover hmono walks b 0) x =
      HodgeLean.Foundations.Library.Topology.h1DualMark
        (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 0
        ((CommonPrymVariation.periodMark (MarkedFullBaseGlobalSheet.centreCover b)).symm
          (saturationMark hcover hmono walks b x : (fullBasePeriods hcover hmono walks).fiber b)) :=
  prymCohomology_iso_apply hcover hmono walks b 0 x

/-- **`L_geo^Prym ≅ b2b_dualLocalSystem H`, flat.** The induced map `Ψ_b` is bijective on every
fibre and carries transport of `prymCohomology` to the contragredient transport of the dual Prym
periods.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, l.465–469 (the Prym
local system of the family, checked against source); Voisin, *Hodge Theory and Complex Algebraic
Geometry I* (2002), §9.1–9.2 (`R¹f_*ℚ` dual to `R₁f_*ℚ`, citation not checked against the text);
`dualRestriction_quotientIso_comp`. -/
theorem prymCohomology_iso
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    (∀ b, Function.Bijective (prymCohomologyMap hcover hmono walks b)) ∧
    ∀ {b b' : boundary_punctured 17} (γ : Path.Homotopic.Quotient b b')
      (y : (prymCohomology hcover hmono walks).fiber b),
      (b2b_dualLocalSystem (periods hcover hmono walks)).transport γ
          (prymCohomologyMap hcover hmono walks b y) =
        prymCohomologyMap hcover hmono walks b' ((prymCohomology hcover hmono walks).transport γ y) :=
  prymCohomology_iso_aux hcover hmono walks

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) :
    Function.Bijective (prymCohomologyMap hcover hmono walks b) :=
  (prymCohomology_iso hcover hmono walks).1 b

end HodgeLean.Foundations.Program.G34Native.PrymCohomology

#print axioms HodgeLean.Foundations.Program.G34Native.PrymCohomology.prymCohomology_iso_apply
#print axioms HodgeLean.Foundations.Program.G34Native.PrymCohomology.prymCohomology_iso
