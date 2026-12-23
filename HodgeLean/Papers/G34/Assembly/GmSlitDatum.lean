module

public import HodgeLean.Papers.G34.Assembly.GmSlitDatumDefs

@[expose] public section

/-!
# Chain C unit C19, generic layer: the laws of `gmFlatIsoOf` and `prymSlitDataGmOf`

PAPER: weil-qsqrt3-v1.5.tex §5 and §8.1, Lemma 8.1 `lem:gm`, l.467–473.
The paper's own construction.

* `prymSlitDataGmOf_variation_L`: the local system of the carried datum is `ofLocallyConstant G`
  (definitional, through `d1_PolarizedVHS.transfer`);
* `pinTransfer_gmFlatIsoOf_data` (adapter A2): the data of `prymSlitPin` carried along
  `gmFlatIsoOf hG φ Ψ` is `prymSlitDataGmOf hG φ Ψ`;
* `pinTransfer_gmFlatIsoOf_L` (adapter A3): the root local system of that pin is
  `ofLocallyConstant G`;
* `gmFlatIsoOf_equiv_apply`: the fibre map of `gmFlatIsoOf hG φ Ψ` is the stalk map of `φ⁻¹`, then
  `Ψ`, then `prymFlatIsoLeray`.

All four are definitional. Not claimed: anything about the sheaf inputs (units C8, C11, C17).
-/

noncomputable section

open CategoryTheory HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs
open HodgeLean.Adapters HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34GmSlitDatum

open PrymCohomology (prymCohomology)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual

/-- The local system of F′2's datum carried along `gmFlatIsoOf hG φ Ψ` is `ofLocallyConstant G`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i), l.467–469 (checked against
source); `d1_PolarizedVHS.transfer` (sets `L := L'`); `G34ActualPinsGeo.dataTransfer_variation`. -/
theorem prymSlitDataGmOf_variation_L
    {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of (boundary_punctured 17))}
    {hF : d1_LocalSystem.IsLocallyConstantSheaf F} (hG : d1_LocalSystem.IsLocallyConstantSheaf G)
    (φ : F ≅ G)
    (Ψ : (d1_LocalSystem.ofLocallyConstant F hF).FlatIso
      (prymCohomology hcoverActual hmonoActual walksActual)) :
    (prymSlitDataGmOf hG φ Ψ).variation.L = d1_LocalSystem.ofLocallyConstant G hG :=
  rfl

/-- Adapter A2: the slit pin `prymSlitPin` carried along `gmFlatIsoOf hG φ Ψ` has data
`prymSlitDataGmOf hG φ Ψ`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemmas 8.1–8.2, l.467–480 (checked against source);
definitions of `G34ActualPinsGeo.pinTransfer` and `prymSlitDataGmOf`. -/
theorem pinTransfer_gmFlatIsoOf_data
    {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of (boundary_punctured 17))}
    {hF : d1_LocalSystem.IsLocallyConstantSheaf F} (hG : d1_LocalSystem.IsLocallyConstantSheaf G)
    (φ : F ≅ G)
    (Ψ : (d1_LocalSystem.ofLocallyConstant F hF).FlatIso
      (prymCohomology hcoverActual hmonoActual walksActual)) :
    (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin (gmFlatIsoOf hG φ Ψ)).data =
      prymSlitDataGmOf hG φ Ψ :=
  rfl

/-- Adapter A3: the root local system of `prymSlitPin` carried along `gmFlatIsoOf hG φ Ψ` is
`ofLocallyConstant G`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i), l.467–469 (checked against
source); `G34ActualPinsGeo.pinTransfer_L`. -/
theorem pinTransfer_gmFlatIsoOf_L
    {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of (boundary_punctured 17))}
    {hF : d1_LocalSystem.IsLocallyConstantSheaf F} (hG : d1_LocalSystem.IsLocallyConstantSheaf G)
    (φ : F ≅ G)
    (Ψ : (d1_LocalSystem.ofLocallyConstant F hF).FlatIso
      (prymCohomology hcoverActual hmonoActual walksActual)) :
    (MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer
      G34PrymSlitDatum.prymSlitPin (gmFlatIsoOf hG φ Ψ)).data).variation.L =
      d1_LocalSystem.ofLocallyConstant G hG :=
  G34ActualPinsGeo.pinTransfer_L _ _

/-- The fibre map of `gmFlatIsoOf hG φ Ψ` at `b`: the stalk map of `φ⁻¹`, then `Ψ_b`, then
`prymFlatIsoLeray_b`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i) and its proof, l.467–473
(checked against source); definitions of `gmFlatIsoOf` and `d1_LocalSystem.FlatIso.trans`. -/
theorem gmFlatIsoOf_equiv_apply
    {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of (boundary_punctured 17))}
    {hF : d1_LocalSystem.IsLocallyConstantSheaf F} (hG : d1_LocalSystem.IsLocallyConstantSheaf G)
    (φ : F ≅ G)
    (Ψ : (d1_LocalSystem.ofLocallyConstant F hF).FlatIso
      (prymCohomology hcoverActual hmonoActual walksActual))
    (b : boundary_punctured 17) (v : (d1_LocalSystem.ofLocallyConstant G hG).fiber b) :
    (gmFlatIsoOf hG φ Ψ).equiv b v = G34LerayPin.prymFlatIsoLeray.equiv b
      (Ψ.equiv b ((d1_LocalSystem.sheafIsoFlatIso (hF := hG) (hG := hF) φ.symm).equiv b v)) :=
  rfl

end HodgeLean.Papers.G34.G34GmSlitDatum
