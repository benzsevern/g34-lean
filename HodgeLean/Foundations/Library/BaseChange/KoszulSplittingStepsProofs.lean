module

public import HodgeLean.Foundations.Library.BaseChange.KoszulSplittingStepsDefs
public import HodgeLean.Foundations.Library.BaseChange.KoszulPullbackTensorExact
public import HodgeLean.Foundations.Library.BaseChange.ModulesTensorQuasicoherence
public import HodgeLean.Foundations.Library.BaseChange.KoszulComplexSteps
public import HodgeLean.Foundations.Library.BaseChange.KoszulComplexAssembly

/-! # Bodies of the one-step statements under the Koszul splitting on a closed subscheme

* `projectiveKoszulLocallySplit_aux`: from the locally contractible Koszul complex and the
  splitting of locally contractible complexes of quasi-coherent modules
  (`KoszulComplexAssembly.projectiveKoszulLocallySplit_of_complex`, statements in
  `KoszulComplexSteps`).
* `locallySplitPullbackTensor_aux`: `KoszulPullbackTensorExact.locallySplitPullbackTensor_holds`.
* `modulesTensorQuasicoherent_aux`: `ModulesTensorQuasicoherence.modulesTensorQuasicoherent_holds`.
-/

@[expose] public section

namespace HodgeLean.Foundations.Library.BaseChange.KoszulSplittingSteps

universe u

theorem projectiveKoszulLocallySplit_aux : ProjectiveKoszulLocallySplit.{u} :=
  KoszulComplexAssembly.projectiveKoszulLocallySplit_of_complex
    KoszulComplexSteps.projectiveKoszulComplexLocallyContractible
    KoszulComplexSteps.locallyContractibleComplexSplits

theorem locallySplitPullbackTensor_aux : LocallySplitPullbackTensor.{u} :=
  KoszulPullbackTensorExact.locallySplitPullbackTensor_holds

theorem modulesTensorQuasicoherent_aux : ModulesTensorQuasicoherent.{u} :=
  ModulesTensorQuasicoherence.modulesTensorQuasicoherent_holds

end HodgeLean.Foundations.Library.BaseChange.KoszulSplittingSteps
