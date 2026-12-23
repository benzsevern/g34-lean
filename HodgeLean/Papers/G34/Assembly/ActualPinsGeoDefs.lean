module

public import HodgeLean.Foundations.Library.LocalSystem.VHSTransfer
public import HodgeLean.Foundations.Program.G34Native.PrymCohomology
public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowWalks
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualHdual

@[expose] public section

/-!
# The geometric slit datum (Leray chain S, unit G3): definitions

- `transferLattice Φ Λ` and `transferCompare D Φ`: the lattice and the fibrewise comparison of a
  slit datum `D`, carried along a flat isomorphism `Φ : L' ≅ D.variation.L` (the lattice is the
  preimage `Φ_b⁻¹ (Λ b)`, the comparison is `D.compare b hb ∘ Φ_b`).
- `prymFlatIso`: unit G1's `Ψ : L_geo^Prym ≅ b2b_dualLocalSystem H` packaged as a
  `d1_LocalSystem.FlatIso` (fibrewise `LinearEquiv.ofBijective` of `prymCohomologyMap`).
- `slitPrymFlatIso`: `Ψ' : L_geo^Prym ≅ SD.variation.L` at the chosen slit datum
  `SD = rootData G34ActualPins.slitComparison.data`, namely `Ψ` followed by the flat isomorphism
  read from the identification `SD.variation.L = b2b_dualLocalSystem H`
  (`G34ActualHdual.actual_L_eq_dual`). This is the one place the defining conjunct of `SD` is read.

Assembly instrument: definitions only.
-/

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Papers.G34.G34ActualPinsGeo

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBasePrymTransport (periods)
open PrymCohomology (prymCohomology prymCohomologyMap prymCohomology_iso)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "rootSlit" =>
  MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data

/-- The lattice carried along a flat isomorphism `Φ : L' ≅ L`: on the fibre at `b`, the preimage
of `Λ b` under `Φ_b`.
Source: Deligne, LNM 163 (1970), ch. I, §1 (transport of structure along an isomorphism of local
systems, citation not checked against the text); Mathlib `Submodule.comap`. -/
def transferLattice {B : Type*} [TopologicalSpace B] {L' L : d1_LocalSystem B}
    (Φ : L'.FlatIso L) (Λ : ∀ b, Submodule ℤ (L.fiber b)) (b : B) :
    Submodule ℤ (L'.fiber b) :=
  (Λ b).comap ((Φ.equiv b).restrictScalars ℤ : L'.fiber b →ₗ[ℤ] L.fiber b)

example {B : Type*} [TopologicalSpace B] (L : d1_LocalSystem B) (b : B) :
    Submodule ℤ (L.fiber b) :=
  transferLattice (d1_LocalSystem.FlatIso.refl L) (fun _ ↦ ⊤) b

/-- The fibrewise comparison of a slit datum `D` carried along `Φ : L' ≅ D.variation.L`:
`D.compare b hb ∘ Φ_b`.
Source: `MarkedDiagonalIntegralDataOf.compare` (G34 v1.5, Proposition 3.1 and Lemma 8.2,
checked against source); Mathlib `LinearEquiv.trans`. -/
def transferCompare {F : g34h_PrymFamily} {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → F.S} (D : MarkedDiagonalIntegralDataOf F W s)
    {L' : d1_LocalSystem (boundary_punctured 17)} (Φ : L'.FlatIso D.variation.L)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    L'.fiber b ≃ₗ[ℚ] HQ (F.fiber (s ⟨_, D.chart_mem b hb⟩)).X 1 :=
  (Φ.equiv b).trans (D.compare b hb)

example {F : g34h_PrymFamily} {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → F.S} (D : MarkedDiagonalIntegralDataOf F W s)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    D.variation.L.fiber b ≃ₗ[ℚ] HQ (F.fiber (s ⟨_, D.chart_mem b hb⟩)).X 1 :=
  transferCompare D (d1_LocalSystem.FlatIso.refl _) b hb

/-- Unit G1's flat isomorphism `Ψ : L_geo^Prym ≅ b2b_dualLocalSystem H`, fibrewise the bijection
`prymCohomologyMap` of `prymCohomology_iso`.
Source: `PrymCohomology.prymCohomology_iso` (G34 v1.5, §8.1, l.465–469, checked against source);
Mathlib `LinearEquiv.ofBijective`. -/
def prymFlatIso
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    (prymCohomology hcover hmono walks).FlatIso
      (b2b_dualLocalSystem (periods hcover hmono walks)) where
  equiv b := LinearEquiv.ofBijective (prymCohomologyMap hcover hmono walks b)
    ((prymCohomology_iso hcover hmono walks).1 b)
  flat γ y := (prymCohomology_iso hcover hmono walks).2 γ y

example : (prymCohomology hcoverActual hmonoActual walksActual).FlatIso
    (b2b_dualLocalSystem (periods hcoverActual hmonoActual walksActual)) :=
  prymFlatIso _ _ _

set_option maxHeartbeats 400000 in
/-- `Ψ' : L_geo^Prym ≅ SD.variation.L` at the chosen slit datum: `prymFlatIso` followed by the
flat isomorphism read from the identification `SD.variation.L = b2b_dualLocalSystem H`
(`G34ActualHdual.actual_L_eq_dual`, the defining conjunct of `SD`, read once here).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, l.465–469 (checked
against source); `prymFlatIso`, `G34ActualHdual.actual_L_eq_dual`. -/
def slitPrymFlatIso :
    (prymCohomology hcoverActual hmonoActual walksActual).FlatIso (rootSlit).variation.L :=
  (prymFlatIso hcoverActual hmonoActual walksActual).trans
    (d1_LocalSystem.FlatIso.ofEq G34ActualHdual.actual_L_eq_dual.symm)

example (b : boundary_punctured 17) :
    slitPrymFlatIso.equiv b = ((prymFlatIso hcoverActual hmonoActual walksActual).equiv b).trans
      ((d1_LocalSystem.FlatIso.ofEq G34ActualHdual.actual_L_eq_dual.symm).equiv b) :=
  rfl

end HodgeLean.Papers.G34.G34ActualPinsGeo
