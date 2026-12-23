module

public import HodgeLean.Foundations.Program.SupplierTower.SupplierTowerZeroNormalIdentification
public import HodgeLean.Foundations.Program.G32Native.CanonicalNormalEulerComparison

/-!
# The normal Euler comparison at the zero-pair geometry, from the self-restriction

Step 3 of the split proof of `supplierTowerZero_normalEuler_comparison` (unit U-L5a-b.2):
`G32Native.canonicalNormalEuler_comparison` at `supplierTowerZero_canonicalAbelGeometry S R k hdegree U` with
`supplierTowerZero_normalIdentification`, taking the self-restriction identity of `U.ι` as a hypothesis.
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
/-- **Normal Euler comparison at the zero-pair geometry, from the self-restriction.** If the normal Euler class of
`c` is the bundle Euler class of the analytic normal bundle of `U.ι`, then for every integrality proof of the point
subscheme it is the transport of `normalKernelGlobalThomClass k`. Source: Bott–Tu, Differential Forms in Algebraic
Topology (1982), §6 (Thom naturality and the zero-section Euler class, citation not checked against the text);
ACGH, Geometry of Algebraic Curves I (1985), Ch. IV §1-§3 (citation not checked against the text). -/
theorem supplierTowerZero_normalEuler_comparison_of_self
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree)
    (c : s2e_supportedClass R.W₀ (s2e_componentCycle U.ι ℚ) k)
    (hself : letI := U.smoothW
      s2e_normalEuler U.ι k c = i1_normalBundleEuler U.ι.left k R.W₀.hom (Over.w U.ι)) :
    ∀ (hpt : IsIntegral (s2c_subscheme U.Q
      ((s2e_s2b_intersectionIdeal k (Finset.univ.erase 0)).comap U.eQ.hom.left)).left),
      letI := hpt
      s2e_normalEuler U.ι k c =
      s2e_classToAbsolute U.Q (s2e_componentCycle (s2c_subschemeι U.Q
        ((s2e_s2b_intersectionIdeal k (Finset.univ.erase 0)).comap U.eQ.hom.left)) ℚ) k
        (relativeCohomologyMap ℚ (2 * k) (normalComponentPointPairIso k U.eQ).inv
          (relativeCohomologyMap ℚ (2 * k) (projectiveNormalSectionPairMap k)
            (normalKernelGlobalThomClass k))) := by
  haveI := supplierTowerZero_canonicalAbelGeometry_integralQ S R k hdegree U
  haveI := supplierTowerZero_canonicalAbelGeometry_compactQ S R k hdegree U
  haveI := supplierTowerZero_canonicalAbelGeometry_t2Q S R k hdegree U
  exact G32Native.canonicalNormalEuler_comparison (supplierTowerZero_canonicalAbelGeometry S R k hdegree U)
    (supplierTowerZero_normalIdentification S R k hdegree U) c hself

#print axioms supplierTowerZero_normalEuler_comparison_of_self

end HodgeLean.Foundations.Program.SupplierTower
