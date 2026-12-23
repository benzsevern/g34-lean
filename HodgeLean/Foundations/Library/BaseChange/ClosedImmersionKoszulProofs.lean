module

public import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszulDefs
import HodgeLean.Foundations.Library.BaseChange.CechEulerAdditivity
import HodgeLean.Foundations.Library.BaseChange.CechEulerBiproduct
import HodgeLean.Foundations.Library.BaseChange.KoszulSplittingAssembly
import HodgeLean.Foundations.Library.BaseChange.KoszulSplittingSteps

/-! # Statement: one-step statements under the closed-immersion Euler recurrence

* `orderedCechEulerShortExact_aux`: the Čech complexes on one cover form a short exact sequence
  (`toOModulePresheafAffSES`), its long exact sequence (`OModulePresheaf.AffSES.exists_connectingHom`)
  bounds the cohomology of the quotient by its neighbours, and the alternating dimension sum of an
  exact sequence of finite-dimensional spaces vanishes.
* `orderedCechEulerBiproductPower_aux`: sections of a finite biproduct are the product of sections,
  so the Čech complex, its cohomology and their dimensions are `m`-fold.
* `closedImmersionKoszulSplitting_aux`: the Koszul complex of the coordinates on standard projective
  space, twisted by `d + n + 1`; on each standard chart the invertible coordinate gives a contracting
  homotopy, so pullback along the closed immersion and tensor product with `M` keep it exact; the
  `Z i` are its images. Assembled in
  `KoszulSplittingAssembly.closedImmersionKoszulSplitting_of_steps` from the three steps of
  `KoszulSplittingSteps`.
-/

@[expose] public section

namespace HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszul

universe u

theorem orderedCechEulerShortExact_aux : OrderedCechEulerShortExact.{u} :=
  CechEulerAdditivity.orderedCechEulerShortExact_of_les

theorem orderedCechEulerBiproductPower_aux : OrderedCechEulerBiproductPower.{u} :=
  CechEulerBiproduct.orderedCechEulerBiproductPower_of_cochains

theorem closedImmersionKoszulSplitting_aux : ClosedImmersionKoszulSplitting.{u} :=
  KoszulSplittingAssembly.closedImmersionKoszulSplitting_of_steps
    KoszulSplittingSteps.projectiveKoszulLocallySplit
    KoszulSplittingSteps.locallySplitPullbackTensor
    KoszulSplittingSteps.modulesTensorQuasicoherent

end HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszul
