module

public import HodgeLean.Papers.G34.Assembly.LerayPinDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.OfLocallyConstant

@[expose] public section

/-!
# Chain C unit C19, generic layer: the Gauss–Manin flat isomorphism and the slit datum it carries

PAPER: weil-qsqrt3-v1.5.tex §5 and §8.1, Lemma 8.1 `lem:gm`, l.467–473 (the Gauss–Manin local
system of the Prym family is the Prym local system).
The paper's own construction.

For locally constant sheaves `F`, `G` of `ℚ`-vector spaces on `B = boundary_punctured 17`, an
isomorphism `φ : F ≅ G` (unit C8's sheaf isomorphism, as data) and a flat isomorphism
`Ψ : ofLocallyConstant F ≅ prymCohomology` (unit C17's shape):

* `gmFlatIsoOf hG φ Ψ`: the flat isomorphism `ofLocallyConstant G ≅ (rootData prymSlitPin.data).variation.L`,
  the composite of `sheafIsoFlatIso φ.symm`, `Ψ` and `G34LerayPin.prymFlatIsoLeray`;
* `prymSlitDataGmOf hG φ Ψ`: F′2's datum `prymSlitData` carried along it
  (`G34ActualPinsGeo.dataTransfer`), so its local system is `ofLocallyConstant G`.

Every input is a binder; this layer reads no statement. The concrete layer
(`G34GmFlatIso`, namespace `LemGm`) instantiates it at unit C8's sheaves and unit C17's flat
isomorphism. Not claimed: local constancy of either sheaf (unit C11), the existence of `φ` as data
(unit C8 states it as `Nonempty`), the fibre identification behind `Ψ` (unit C17).
-/

noncomputable section

open CategoryTheory HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs
open HodgeLean.Adapters HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34GmSlitDatum

open PrymCohomology (prymCohomology)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual

set_option maxHeartbeats 400000 in
/-- **The Gauss–Manin flat isomorphism, generic in its sheaf inputs.** For locally constant sheaves
`F`, `G` of `ℚ`-vector spaces on `boundary_punctured 17`, `φ : F ≅ G` and
`Ψ : ofLocallyConstant F ≅ prymCohomology` flat, the composite
`ofLocallyConstant G ≅ ofLocallyConstant F ≅ prymCohomology ≅ (rootData prymSlitPin.data).variation.L`
(stalk maps of `φ⁻¹`, then `Ψ`, then `prymFlatIsoLeray`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i) and its proof, l.467–473
(checked against source); `d1_LocalSystem.sheafIsoFlatIso`, `G34LerayPin.prymFlatIsoLeray`. -/
def gmFlatIsoOf {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of (boundary_punctured 17))}
    {hF : d1_LocalSystem.IsLocallyConstantSheaf F} (hG : d1_LocalSystem.IsLocallyConstantSheaf G)
    (φ : F ≅ G)
    (Ψ : (d1_LocalSystem.ofLocallyConstant F hF).FlatIso
      (prymCohomology hcoverActual hmonoActual walksActual)) :
    (d1_LocalSystem.ofLocallyConstant G hG).FlatIso
      (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L :=
  (d1_LocalSystem.sheafIsoFlatIso φ.symm).trans (Ψ.trans G34LerayPin.prymFlatIsoLeray)

example {F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of (boundary_punctured 17))}
    {hF : d1_LocalSystem.IsLocallyConstantSheaf F}
    (Ψ : (d1_LocalSystem.ofLocallyConstant F hF).FlatIso
      (prymCohomology hcoverActual hmonoActual walksActual)) :
    (d1_LocalSystem.ofLocallyConstant F hF).FlatIso
      (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L :=
  gmFlatIsoOf hF (Iso.refl F) Ψ

set_option maxHeartbeats 400000 in
/-- **F′2's datum with the transferred variation, generic in its sheaf inputs.** The slit datum
`prymSlitPin.data` (F′2's `prymSlitData`) carried along `gmFlatIsoOf hG φ Ψ`: variation
`PrymVHS.transfer (gmFlatIsoOf hG φ Ψ)`, whose local system is `ofLocallyConstant G`; lattice and
comparison pulled back; radius, chart and reference copied.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemmas 8.1–8.2, l.467–480 (checked against
source); `G34ActualPinsGeo.dataTransfer`, `gmFlatIsoOf`. -/
def prymSlitDataGmOf {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of (boundary_punctured 17))}
    {hF : d1_LocalSystem.IsLocallyConstantSheaf F} (hG : d1_LocalSystem.IsLocallyConstantSheaf G)
    (φ : F ≅ G)
    (Ψ : (d1_LocalSystem.ofLocallyConstant F hF).FlatIso
      (prymCohomology hcoverActual hmonoActual walksActual)) :
    MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select :=
  G34ActualPinsGeo.dataTransfer G34PrymSlitDatum.prymSlitPin.data (gmFlatIsoOf hG φ Ψ)

example {F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of (boundary_punctured 17))}
    {hF : d1_LocalSystem.IsLocallyConstantSheaf F}
    (Ψ : (d1_LocalSystem.ofLocallyConstant F hF).FlatIso
      (prymCohomology hcoverActual hmonoActual walksActual)) :
    MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select :=
  prymSlitDataGmOf hF (Iso.refl F) Ψ

end HodgeLean.Papers.G34.G34GmSlitDatum
