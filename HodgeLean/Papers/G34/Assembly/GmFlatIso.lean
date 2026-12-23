module

public import HodgeLean.Papers.G34.Assembly.GmSlitDatum
public import HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicPrym
public import HodgeLean.Foundations.Program.G34Native.LemGm.Deck

@[expose] public section

/-!
# Chain C unit C19: `gmFlatIso`, `prymSlitDataGm`, `prymSlitDataGm_variation_L`

PAPER: weil-qsqrt3-v1.5.tex §5 and §8.1, Lemma 8.1 `lem:gm`, l.467–473 (the Gauss–Manin local
system of the Prym family, `R¹π̄_*(j_*L')`, is the Prym local system).
The paper's own construction.

At the actual printed family, `B = boundary_punctured 17`, `G` the printed reflection group:

* `gmLocalSystem L' 𝓑 hG`: the rational local system of `R¹π̄_*(j_*L')`, read through a
  `ℚ`-structure `𝓑` and its local constancy `hG`;
* `gmFlatIso`: `gmLocalSystem ≅ (rootData prymSlitPin.data).variation.L` flat, the
  composite of the stalk maps of unit C8's sheaf isomorphism `gmSheafIsoDeck (K := ℚ) V L' eL 1`
  (inverted, lifted to `ℚ`), unit C17's `isotypicR1_flatIso_prymCohomology` and
  `G34LerayPin.prymFlatIsoLeray` (`prymCohomology_iso` bundled, then `b2b_vhs_L`);
* `prymSlitDataGm`: F′2's datum carried along `gmFlatIso` (`G34ActualPinsGeo.dataTransfer`,
  so `pinTransfer prymSlitPin gmFlatIso` has this data by definition, adapter A2);
* `prymSlitDataGm_variation_L`: its local system is `gmLocalSystem`, by definition.

The sheaf isomorphism is unit C8's data def `gmSheafIsoDeck`, read
directly; no element is chosen from a `Nonempty`.
The local constancy inputs are unit C11's binders `hF` and `hG`. Unit C17 supplies the fibre
identification through `IsotypicPrym.isotypicR1_fibreIdentification`. This module instantiates the
laws in `G34GmSlitDatum`.
-/

noncomputable section

open CategoryTheory HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs
open HodgeLean.Adapters HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Library.HigherDirectImage HodgeLean.Foundations.Library.SheafLocalSystem
open HodgeLean.Papers.G34

namespace HodgeLean.Foundations.Program.G34Native.LemGm

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual

/-- **The Gauss–Manin local system `R¹π̄_*(j_*L')`.** For an abelian sheaf `L'` on the branch-free
open `𝒰 ⊂ B × ℙ¹`, a `ℚ`-structure `𝓑` on `R¹π̄_*(j_*L')` and its local constancy, the rational
local system of the locally constant sheaf `𝓑.sheaf` (fibre: the stalk).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i), l.467–469 (checked
against source); `d1_LocalSystem.ofLocallyConstant`. -/
def gmLocalSystem
    (L' : TopCat.Sheaf AddCommGrpCat.{0}
      ((TopologicalSpace.Opens.toTopCat (TopCat.of (boundary_punctured 17 × OnePoint ℂ))).obj
        ConnectedPuncturedActual.actualBranchFree))
    (𝓑 : SheafModuleStructure ℚ
      (((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived 1).obj
        ((Stacks.Topology.pushforwardSheafFunctor
          ConnectedPuncturedActual.actualBranchFree.inclusion').obj L')))
    (hG : d1_LocalSystem.IsLocallyConstantSheaf 𝓑.sheaf) :
    d1_LocalSystem (boundary_punctured 17) :=
  d1_LocalSystem.ofLocallyConstant 𝓑.sheaf hG

/-- `|G|` is invertible in `ℚ`, the Maschke hypothesis of `gmSheafIsoDeck` at `K = ℚ`.
Source: J.-P. Serre, Linear Representations of Finite Groups, GTM 42 (1977), §1.3, Theorem 1
(Maschke; citation not checked against the text); Mathlib `Nat.card_pos`. -/
theorem gmFlatIso_card_ne_zero : NeZero (Nat.card PrintedReflectionGroup : ℚ) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

attribute [local instance] gmFlatIso_card_ne_zero

set_option maxHeartbeats 400000 in
/-- **`gmFlatIso` (unit C19).** `lem:gm` (i) at the consumer's types: the Gauss–Manin local system
`R¹π̄_*(j_*L')` is flatly isomorphic to the local system of F′2's datum (the Prym period VHS), by
the composite of the stalk maps of the inverse of unit C8's `gmSheafIsoDeck` (lifted to `ℚ`), unit C17's
`isotypicR1_flatIso_prymCohomology` and `prymFlatIsoLeray`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i) and its proof,
l.467–473 (checked against source); `G34GmSlitDatum.gmFlatIsoOf`,
`SheafModuleStructure.ratIsoOfIso`, `gmSheafIsoDeck`, `isotypicR1_flatIso_prymCohomology`. -/
def gmFlatIso (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
    [Module.Finite (MonoidAlgebra ℚ PrintedReflectionGroup) V] (hV : RationalSigmaModule V)
    (𝓐 : SheafModuleStructure ℚ
      ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
          actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf)))
    (hF : d1_LocalSystem.IsLocallyConstantSheaf 𝓐.sheaf)
    (L' : TopCat.Sheaf AddCommGrpCat.{0}
      ((TopologicalSpace.Opens.toTopCat (TopCat.of (boundary_punctured 17 × OnePoint ℂ))).obj
        ConnectedPuncturedActual.actualBranchFree))
    (eL : (TopCat.Sheaf.pullback AddCommGrpCat.{0}
        ConnectedPuncturedActual.actualBranchFree.inclusion').obj
        ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V _).obj
          (actualDeckStructure ℚ).sheaf) ≅ L')
    (𝓑 : SheafModuleStructure ℚ
      (((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived 1).obj
        ((Stacks.Topology.pushforwardSheafFunctor
          ConnectedPuncturedActual.actualBranchFree.inclusion').obj L')))
    (hG : d1_LocalSystem.IsLocallyConstantSheaf 𝓑.sheaf) :
    (gmLocalSystem L' 𝓑 hG).FlatIso
      (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L :=
  G34GmSlitDatum.gmFlatIsoOf hG
    (𝓐.ratIsoOfIso 𝓑 (gmSheafIsoDeck (K := ℚ) V L' eL 1))
    (isotypicR1_flatIso_prymCohomology walksActual V hV 𝓐 hF)

set_option maxHeartbeats 400000 in
/-- **`prymSlitDataGm` (unit C19).** F′2's datum `prymSlitPin.data` with the variation carried
along `gmFlatIso`: variation `PrymVHS.transfer gmFlatIso` (local system `gmLocalSystem`),
lattice and comparison pulled back along `gmFlatIso`, radius, chart and reference copied.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemmas 8.1–8.2, l.467–480 (checked against
source); `G34ActualPinsGeo.dataTransfer`, `gmFlatIso`. -/
def prymSlitDataGm (V : Type) [AddCommGroup V]
    [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
    [Module.Finite (MonoidAlgebra ℚ PrintedReflectionGroup) V] (hV : RationalSigmaModule V)
    (𝓐 : SheafModuleStructure ℚ
      ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
          actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf)))
    (hF : d1_LocalSystem.IsLocallyConstantSheaf 𝓐.sheaf)
    (L' : TopCat.Sheaf AddCommGrpCat.{0}
      ((TopologicalSpace.Opens.toTopCat (TopCat.of (boundary_punctured 17 × OnePoint ℂ))).obj
        ConnectedPuncturedActual.actualBranchFree))
    (eL : (TopCat.Sheaf.pullback AddCommGrpCat.{0}
        ConnectedPuncturedActual.actualBranchFree.inclusion').obj
        ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V _).obj
          (actualDeckStructure ℚ).sheaf) ≅ L')
    (𝓑 : SheafModuleStructure ℚ
      (((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived 1).obj
        ((Stacks.Topology.pushforwardSheafFunctor
          ConnectedPuncturedActual.actualBranchFree.inclusion').obj L')))
    (hG : d1_LocalSystem.IsLocallyConstantSheaf 𝓑.sheaf) :
    MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select :=
  G34ActualPinsGeo.dataTransfer G34PrymSlitDatum.prymSlitPin.data
    (gmFlatIso V hV 𝓐 hF L' eL 𝓑 hG)

/-- **`prymSlitDataGm_variation_L` (unit C19).** The local system of the chain C datum is the
Gauss–Manin local system `R¹π̄_*(j_*L')`, by construction (`d1_PolarizedVHS.transfer` sets
`L := L'`); its comparison with the Prym periods is `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i), l.467–469 (checked
against source); `G34GmSlitDatum.prymSlitDataGmOf_variation_L`. -/
theorem prymSlitDataGm_variation_L (V : Type) [AddCommGroup V]
    [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
    [Module.Finite (MonoidAlgebra ℚ PrintedReflectionGroup) V] (hV : RationalSigmaModule V)
    (𝓐 : SheafModuleStructure ℚ
      ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
          actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf)))
    (hF : d1_LocalSystem.IsLocallyConstantSheaf 𝓐.sheaf)
    (L' : TopCat.Sheaf AddCommGrpCat.{0}
      ((TopologicalSpace.Opens.toTopCat (TopCat.of (boundary_punctured 17 × OnePoint ℂ))).obj
        ConnectedPuncturedActual.actualBranchFree))
    (eL : (TopCat.Sheaf.pullback AddCommGrpCat.{0}
        ConnectedPuncturedActual.actualBranchFree.inclusion').obj
        ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V _).obj
          (actualDeckStructure ℚ).sheaf) ≅ L')
    (𝓑 : SheafModuleStructure ℚ
      (((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived 1).obj
        ((Stacks.Topology.pushforwardSheafFunctor
          ConnectedPuncturedActual.actualBranchFree.inclusion').obj L')))
    (hG : d1_LocalSystem.IsLocallyConstantSheaf 𝓑.sheaf) :
    (prymSlitDataGm V hV 𝓐 hF L' eL 𝓑 hG).variation.L = gmLocalSystem L' 𝓑 hG :=
  rfl

end HodgeLean.Foundations.Program.G34Native.LemGm
