module

public import HodgeLean.Foundations.Library.BaseChange.KoszulContractionStepsDefs
public import HodgeLean.Foundations.Library.BaseChange.KoszulComplexContraction
public import HodgeLean.Foundations.Library.BaseChange.TwistingCoordinateTensorMaps

/-! # Statement: one-step statements under the locally contractible projective Koszul complex

* `koszulComplexContractible_aux`: body
  `KoszulComplexContraction.koszulComplexContractible_holds` (summands of term `j` labelled by the
  `j`-element subsets of `Fin (n + 1)`; differential with entry `(-1)^{#{m ∈ S | m < a}} xₐ` from
  `S` to `S ∪ {a}`; contraction with entry `(-1)^{…} F (xₗ)⁻¹` from `S ∪ {l}` to `S`).
* `twistingCoordinateMaps_aux`: body
  `TwistingCoordinateTensorMaps.twistingCoordinateMaps_holds` (`xₗ e` sends a section `m` of
  `𝒪(e)` to `m ⊗ Xₗ`; on `ProjSpace.standardOpen i` both `Xₗ` and `Xₘ` are multiples of `Xᵢ`, which
  gives the commutation; on `ProjSpace.standardOpen l` the section `Xₗ` is a frame, so `xₗ e` is
  bijective on sections there and pulls back to an isomorphism).
-/

@[expose] public section

namespace HodgeLean.Foundations.Library.BaseChange.KoszulContractionSteps

universe u

theorem koszulComplexContractible_aux : KoszulComplexContractible.{u} :=
  HodgeLean.Foundations.Library.BaseChange.KoszulComplexContraction.koszulComplexContractible_holds

theorem twistingCoordinateMaps_aux : TwistingCoordinateMaps.{u} :=
  HodgeLean.Foundations.Library.BaseChange.TwistingCoordinateTensorMaps.twistingCoordinateMaps_holds

end HodgeLean.Foundations.Library.BaseChange.KoszulContractionSteps
