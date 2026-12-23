module

public import HodgeLean.Foundations.Library.BaseChange.KoszulComplexStepsDefs
public import HodgeLean.Foundations.Library.BaseChange.LocallyContractibleSplitting
public import HodgeLean.Foundations.Library.BaseChange.KoszulContractionSteps
public import HodgeLean.Foundations.Library.BaseChange.KoszulContractionAssembly

/-! # Statement: one-step statements under the projective Koszul splitting

* `projectiveKoszulComplexLocallyContractible_aux`: body
  `KoszulContractionAssembly.projectiveKoszulComplexLocallyContractible_of_steps` from two
  one-step statements in `KoszulContractionSteps` (the Koszul contraction of commuting maps in a
  preadditive category, and the coordinate maps `𝒪(e) ⟶ 𝒪(e + 1)` on `ℙⁿ_k`).
* `locallyContractibleComplexSplits_aux`: body
  `LocallyContractibleSplitting.locallyContractibleComplexSplits_holds` (`W i` the kernel of
  `δ (i + 1)`; exactness, the monomorphism `δ 0` and the epimorphism `δ n` are local, and near
  every point the contracting homotopy gives a retraction of `W i → K (i + 1)`).
-/

@[expose] public section

namespace HodgeLean.Foundations.Library.BaseChange.KoszulComplexSteps

universe u

theorem projectiveKoszulComplexLocallyContractible_aux :
    ProjectiveKoszulComplexLocallyContractible.{u} :=
  KoszulContractionAssembly.projectiveKoszulComplexLocallyContractible_of_steps
    KoszulContractionSteps.koszulComplexContractible KoszulContractionSteps.twistingCoordinateMaps

theorem locallyContractibleComplexSplits_aux : LocallyContractibleComplexSplits.{u} :=
  LocallyContractibleSplitting.locallyContractibleComplexSplits_holds

end HodgeLean.Foundations.Library.BaseChange.KoszulComplexSteps
