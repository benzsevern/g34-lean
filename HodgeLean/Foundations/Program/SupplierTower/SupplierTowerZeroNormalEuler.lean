module

public import HodgeLean.Foundations.Program.SupplierTower.SupplierTowerZeroEulerComparison

/-!
# The normal Euler comparison on the zero-pair component of a supplier-chart tower

Final assembly of a four-module proof: at a zero-pair geometry `U` of a supplier-chart tower and a supported cycle
class `c` of its component `U.ι`, the normal Euler class `s2e_normalEuler U.ι k c` is the transport of
`normalKernelGlobalThomClass k`, for every integrality proof of the point subscheme: the hypothesis `hcomparison`
of `supplierTowerZero_signed_of_comparison`. The steps are `SupplierTowerZeroSelfRestriction` (self-restriction
from `TubularEuler.retained_euclidean_normal_field_aux`), `SupplierTowerZeroNormalIdentification`
(`canonicalNormalIdentification` at `supplierTowerZero_canonicalAbelGeometry`) and
`SupplierTowerZeroEulerComparison` (`canonicalNormalEuler_comparison`). The proof follows G32's
`jointSelectedZeroSigned_projective` (template only,
`fa98d59498^:HodgeLean/Foundations/Program/G32Native/ResidueJointSelectedZeroSignedProjective.lean:41`). The
contract check is in `SupplierTowerZeroNormalEulerChecks`.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular Bundle
open scoped Manifold ContDiff
open HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Foundations.TubularEuler HodgeLean.Foundations.BundleThom
open HodgeLean.Foundations.Program.G32Native.EulerModel

namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

attribute [local instance] SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY
  SupplierCyclicChartTower.integralZ SupplierCyclicChartTower.smoothZ
  SupplierCyclicChartTower.projectiveZ SupplierCyclicChartTower.integralW
  SupplierCyclicChartTower.projectiveW SupplierCyclicChartTower.integralB
  SupplierCyclicChartTower.smoothB SupplierCyclicChartTower.projectiveB
  SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC
  SupplierCyclicChartTower.finiteQ SupplierCyclicChartTower.finiteGamma
  SupplierCyclicChartTower.finiteBeta SupplierCyclicChartTower.finiteP
  SupplierTowerZeroGeometry.integralQ SupplierTowerZeroGeometry.projectiveQ
  SupplierTowerZeroGeometry.smoothQ SupplierTowerZeroGeometry.immersion

set_option maxRecDepth 4000 in
/-- **Normal Euler comparison on the zero-pair component (U-L5a-b.2).** At a zero-pair geometry `U`
of a supplier-chart tower with `h + 1 = 2k` and a supported cycle class `c` of its component `U.ι`,
for every integrality proof of the point subscheme of `Q ≅ P^k`, the normal Euler class
`s2e_normalEuler U.ι k c` is the transport of the global Thom class `normalKernelGlobalThomClass k`
of the model normal bundle: the hypothesis `hcomparison` of `supplierTowerZero_signed_of_comparison`.
Source: Bott–Tu, Differential Forms in Algebraic Topology (1982), §6 (Thom naturality and the
zero-section Euler class, citation not checked against the text); ACGH, Geometry of Algebraic Curves
I (1985), Ch. IV §1-§3 (the canonical Abel fibre and its normal bundle, citation not checked against
the text); G32 v1.0.1 step 13 (`jointSelectedZeroSigned_projective`, template). -/
theorem supplierTowerZero_normalEuler_comparison
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree)
    (c : s2e_supportedClass R.W₀ (s2e_componentCycle U.ι ℚ) k)
    (hc : a3b4_IsCycleClass R.W₀.hom (s2e_componentCycle U.ι ℚ) k c) :
    ∀ (hpt : IsIntegral (s2c_subscheme U.Q
      ((s2e_s2b_intersectionIdeal k (Finset.univ.erase 0)).comap U.eQ.hom.left)).left),
      letI := hpt
      s2e_normalEuler U.ι k c =
      s2e_classToAbsolute U.Q (s2e_componentCycle (s2c_subschemeι U.Q
        ((s2e_s2b_intersectionIdeal k (Finset.univ.erase 0)).comap U.eQ.hom.left)) ℚ) k
        (relativeCohomologyMap ℚ (2 * k) (normalComponentPointPairIso k U.eQ).inv
          (relativeCohomologyMap ℚ (2 * k) (projectiveNormalSectionPairMap k)
            (normalKernelGlobalThomClass k))) := by
  letI := U.smoothW
  exact supplierTowerZero_normalEuler_comparison_of_self S R k hdegree U c
    (supplierTowerZero_component_selfRestriction U.ι k c hc)

#print axioms supplierTowerZero_normalEuler_comparison

end HodgeLean.Foundations.Program.SupplierTower
