module

public import HodgeLean.Papers.G34.Assembly.GmFlatIso
public import HodgeLean.Papers.G34.Assembly.GmPinAdapters
public import HodgeLean.Papers.G34.Assembly.PhiWire

@[expose] public section

/-!
# PHI-1 wiring unit W3: the chain C slit pin and Top's `hdual` there

PAPER: weil-qsqrt3-v1.5.tex §8.1, Lemma 8.1 `lem:gm` (l.467–473) and Theorem A (l.77–79).

At the inputs of unit C19 (`V`, `hV`, `𝓐`, `hF`, `L'`, `eL`, `𝓑`, `hG`, the binders of
`LemGm.gmFlatIso`):

* `slitComparisonPinGm`: `prymSlitPin` carried along `gmFlatIso`
  (`G34ActualPinsGeo.pinTransfer`);
* adapter A2 `slitComparisonPinGm_data`: its data is C19's `prymSlitDataGm` (`rfl`: C19 defines
  `prymSlitDataGm` by `G34ActualPinsGeo.dataTransfer`);
* adapter A3 `slitComparisonPinGm_rootData_L`: its root local system is C19's `gmLocalSystem`
  (`G34ActualPinsGeo.pinTransfer_L`, by definition);
* adapter A5 `slitComparisonPinGm_universe`: the implicit `L' : d1_LocalSystem (boundary_punctured 17)`
  of `pinTransfer` (and of units W1, W2) is `gmLocalSystem` itself, with no universe lift (`rfl`);
* `g34_actual_hdual_gm`: Top's `hdual` text at `slitComparisonPinGm`, which is unit
  W1's `G34PhiWire.g34_phi1_of_chainC` at `gmFlatIso`.

Adapters A1, A4, A6 (no `gmFlatIso` in their statements) are in `GmPinAdapters`. The sibling final
at the chain C pin is in `TopOfOpenGm`. Route A's finals are not changed, and
`G34PlaneWitnessActual.actual_hdual` is not read (its `slitPin = G34ActualPins.slitComparison`
hypothesis has no proof at `slitComparisonPinGm`, last paragraph).
The local constancy inputs are unit C11's binders `hF` and `hG`. This module uses unit C19's
`gmFlatIso`, which uses the fibre identification supplied by unit C17 in `IsotypicPrym`.
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open CategoryTheory HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs
open HodgeLean.Adapters HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Library.HigherDirectImage HodgeLean.Foundations.Library.SheafLocalSystem

namespace HodgeLean.Papers.G34.G34GmPin

open LemGm

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual

attribute [local instance] gmFlatIso_card_ne_zero

set_option maxHeartbeats 400000 in
/-- **The chain C slit pin** (unit W3). F′2's choice-free pin `prymSlitPin` carried along chain
C's `gmFlatIso`, the flat isomorphism of `lem:gm` (i) from the Gauss–Manin local system
`R¹π̄_*(j_*L')` to the local system of F′2's datum: its local system is `gmLocalSystem`, its
lattice, comparison and reference are F′2's pulled back along `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i)
and its proof, l.467–473 (checked against source); `G34ActualPinsGeo.pinTransfer`,
`G34PrymSlitDatum.prymSlitPin`, `LemGm.gmFlatIso`. -/
def slitComparisonPinGm
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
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
    G34SlitComparisonPin :=
  G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin (gmFlatIso V hV 𝓐 hF L' eL 𝓑 hG)

set_option maxHeartbeats 400000 in
/-- **Adapter A2.** The data of the chain C slit pin is unit C19's datum `prymSlitDataGm`, by
definition (both are `G34ActualPinsGeo.dataTransfer prymSlitPin.data gmFlatIso`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemmas 8.1–8.2,
l.467–480 (checked against source); the definitions of `G34ActualPinsGeo.pinTransfer` and
`LemGm.prymSlitDataGm`. -/
theorem slitComparisonPinGm_data
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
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
    (slitComparisonPinGm V hV 𝓐 hF L' eL 𝓑 hG).data = prymSlitDataGm V hV 𝓐 hF L' eL 𝓑 hG :=
  rfl

set_option maxHeartbeats 400000 in
/-- **Adapter A3.** The root local system of the chain C slit pin is the Gauss–Manin local system
`gmLocalSystem` (`R¹π̄_*(j_*L')`), by definition of `pinTransfer`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i),
l.467–469 (checked against source); `G34ActualPinsGeo.pinTransfer_L`. -/
theorem slitComparisonPinGm_rootData_L
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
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
    (MarkedPhiPoweredTransportSplit.rootData (slitComparisonPinGm V hV 𝓐 hF L' eL 𝓑 hG).data).variation.L =
      gmLocalSystem L' 𝓑 hG :=
  G34ActualPinsGeo.pinTransfer_L _ _

set_option maxHeartbeats 400000 in
/-- **Adapter A5.** The chain C slit pin is `pinTransfer` with its implicit source local system
`L' : d1_LocalSystem (boundary_punctured 17)` (the binder of units W1 and W2) instantiated at
`gmLocalSystem` itself: one type on both sides, no universe lift.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i),
l.467–469 (checked against source); the definitions of `slitComparisonPinGm` and
`LemGm.gmLocalSystem`. -/
theorem slitComparisonPinGm_universe
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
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
    slitComparisonPinGm V hV 𝓐 hF L' eL 𝓑 hG =
      @G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin
        (gmLocalSystem L' 𝓑 hG : d1_LocalSystem (boundary_punctured 17))
        (gmFlatIso V hV 𝓐 hF L' eL 𝓑 hG) :=
  rfl

set_option maxHeartbeats 400000 in
/-- **PHI-1 at the chain C slit pin** (unit W3). Top's `hdual` text (`Assembly/PeriodMap.lean:912`)
at `slitComparisonPinGm`: the reference dual carries the monodromy of the chain C datum around the
`j`-th puncture to transport along the same loop on `b2b_dualLocalSystem periods`. It is unit W1's
law `G34PhiWire.g34_phi1_of_chainC` at chain C's `gmFlatIso`, i.e. the flatness of the
`lem:gm` (i) isomorphism along the meridian.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i)
and its proof (l.467–473, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`G34PhiWire.g34_phi1_of_chainC`, `LemGm.gmFlatIso`. -/
theorem g34_actual_hdual_gm
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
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
    ∀ j x, (g34_phi_actual_reference_dual (slitComparisonPinGm V hV 𝓐 hF L' eL 𝓑 hG))
        (boundary_monodromy (MarkedPhiPoweredTransportSplit.rootData (slitComparisonPinGm V hV 𝓐 hF L' eL 𝓑 hG).data).variation
          (fun _ ↦ (MarkedPhiPoweredTransportSplit.rootData (slitComparisonPinGm V hV 𝓐 hF L' eL 𝓑 hG).data).reference) j x) =
      (b2b_dualLocalSystem (ActualPeriods)).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ (MarkedPhiPoweredTransportSplit.rootData (slitComparisonPinGm V hV 𝓐 hF L' eL 𝓑 hG).data).reference) j))))
        ((g34_phi_actual_reference_dual (slitComparisonPinGm V hV 𝓐 hF L' eL 𝓑 hG)) x) := by
  delta slitComparisonPinGm
  exact G34PhiWire.g34_phi1_of_chainC (gmFlatIso V hV 𝓐 hF L' eL 𝓑 hG)

end HodgeLean.Papers.G34.G34GmPin

#print axioms HodgeLean.Papers.G34.G34GmPin.slitComparisonPinGm
#print axioms HodgeLean.Papers.G34.G34GmPin.slitComparisonPinGm_data
#print axioms HodgeLean.Papers.G34.G34GmPin.slitComparisonPinGm_rootData_L
#print axioms HodgeLean.Papers.G34.G34GmPin.slitComparisonPinGm_universe
#print axioms HodgeLean.Papers.G34.G34GmPin.g34_actual_hdual_gm
