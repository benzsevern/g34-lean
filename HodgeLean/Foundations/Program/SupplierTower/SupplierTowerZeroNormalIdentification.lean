module

public import HodgeLean.Foundations.Program.SupplierTower.SupplierTowerZeroSelfRestriction
public import HodgeLean.Foundations.Program.SupplierTower.SupplierTowerZeroAbelGeometry
public import HodgeLean.Foundations.Program.G32Native.CanonicalAbelProducer
public import HodgeLean.Foundations.Program.G32Native.CoefficientNormalIdentification

/-!
# The canonical normal identification at the zero-pair geometry

Step 2 of the split proof of `supplierTowerZero_normalEuler_comparison` (unit U-L5a-b.2): the coefficient normal
identification read off a `G32Native.CanonicalNormalIdentification` (generic in the canonical Abel geometry), its
value at `G32Native.canonicalNormalIdentification` of `supplierTowerZero_canonicalAbelGeometry S R k hdegree U`, and
the integrality, compactness and Hausdorff instances of that geometry's `Q`, stated once here so that later
modules do not unfold the geometry.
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

/-- The coefficient normal identification of a canonical normal identification: its fibre map and both total-space
continuity statements. Source: Voisin, Hodge Theory and Complex Algebraic Geometry I (2002), §7.1 (normal bundle
comparison, citation not checked against the text). -/
def supplierTowerZero_coefficientOfNormal {A : G32Native.CanonicalAbelGeometry}
    (N : G32Native.CanonicalNormalIdentification A) : G32Native.CoefficientNormalIdentification A where
  fibre := N.fibre
  continuous_forward := N.continuous_forward
  continuous_inverse := N.continuous_inverse

/-- **The canonical normal identification at the zero-pair geometry.** The coefficient normal identification of
`G32Native.canonicalNormalIdentification` at `supplierTowerZero_canonicalAbelGeometry S R k hdegree U`. Source:
ACGH, Geometry of Algebraic Curves I (1985), Ch. IV §1-§3 (canonical Abel fibres, citation not checked against
the text); Voisin, Hodge Theory and Complex Algebraic Geometry I (2002), §7.1 (citation not checked against the
text). -/
def supplierTowerZero_normalIdentification
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree) :
    G32Native.CoefficientNormalIdentification (supplierTowerZero_canonicalAbelGeometry S R k hdegree U) :=
  supplierTowerZero_coefficientOfNormal (G32Native.canonicalNormalIdentification (supplierTowerZero_canonicalAbelGeometry S R k hdegree U))

/-- The component of the canonical Abel geometry of `U` is integral. -/
theorem supplierTowerZero_canonicalAbelGeometry_integralQ
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree) :
    IsIntegral (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).Q.left :=
  (inferInstance : IsIntegral U.Q.left)

/-- The complex points of the component of the canonical Abel geometry of `U` are compact. -/
theorem supplierTowerZero_canonicalAbelGeometry_compactQ
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree) :
    CompactSpace (ComplexPoint (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).Q) :=
  (inferInstance : CompactSpace (ComplexPoint U.Q))

/-- The complex points of the component of the canonical Abel geometry of `U` are Hausdorff. -/
theorem supplierTowerZero_canonicalAbelGeometry_t2Q
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree) :
    T2Space (ComplexPoint (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).Q) :=
  (inferInstance : T2Space (ComplexPoint U.Q))

end HodgeLean.Foundations.Program.SupplierTower
