module

public import HodgeLean.Foundations.Program.SupplierTower.SupplierTowerZeroExports
public import HodgeLean.Foundations.Program.SupplierTower.SupplierTowerZeroSigned
public import HodgeLean.Foundations.Program.G32Native.CanonicalAbelGeometry

/-!
# The zero-pair geometry of a supplier-chart tower as a canonical Abel geometry

The zero-pair geometry `SupplierTowerZeroGeometry S R k hdegree` carries every field of
`G32Native.CanonicalAbelGeometry`; the definition below copies them, with the tower's curve `Z`, base `B₀`,
power quotient `W₀`, symmetric quotient `γ` and étale descent `β₀`. Its dimension, component and projective
identification are those of the zero geometry by `rfl`. A contract check applies
`supplierTowerZero_signed_of_comparison` at this geometry.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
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
  SupplierTowerZeroGeometry.smoothQ

/-- **The zero-pair geometry as a canonical Abel geometry.** The fields of `G32Native.CanonicalAbelGeometry`
read off a zero-pair geometry `U` at a supplier-chart tower with `h + 1 = 2k`: `k`, the tower's `Z`, `B₀`,
`W₀`, the symmetric quotient `γ` indexed by `2k`, the étale `β₀`, and `U`'s `Q`, `ℓ`, `eQ`, `ι`, square and
canonical-slice rows. Source: ACGH, Geometry of Algebraic Curves I (1985), Ch. IV §1-§3 (canonical Abel fibres,
citation not checked against the text); Schoen, Compositio Math. 65 (1988), §2 (the case without blow-ups,
citation not checked against the text). -/
def supplierTowerZero_canonicalAbelGeometry
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree) :
    G32Native.CanonicalAbelGeometry where
  k := k
  Z := R.Z
  B := R.B₀
  W := R.W₀
  Q := U.Q
  integralZ := R.integralZ
  smoothCurve := R.smoothZ
  smoothZ := U.smoothZ
  projectiveZ := R.projectiveZ
  integralB := R.integralB
  smoothB := U.smoothB
  projectiveB := R.projectiveB
  smoothW := U.smoothW
  smoothQ := U.smoothQ
  «γ» := (supplierTowerSymmetricQuotient S R k hdegree).«γ»
  finiteγ := (supplierTowerSymmetricQuotient S R k hdegree).finiteγ
  surjectiveγ := (supplierTowerSymmetricQuotient S R k hdegree).surjectiveγ
  invariantγ := (supplierTowerSymmetricQuotient S R k hdegree).invariantγ
  quotientγ := (supplierTowerSymmetricQuotient S R k hdegree).quotientγ
  «β» := R.β₀
  etaleβ := U.etale
  ℓ := U.ℓ
  eQ := U.eQ
  ι := U.ι
  immersion := U.immersion
  square := U.square
  hd := U.hd
  hg := U.hg
  canonical := U.canonical

/-- The dimension of the canonical Abel geometry of `U` is `k`. -/
theorem supplierTowerZero_canonicalAbelGeometry_k
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree) :
    (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).k = k := rfl

/-- The component of the canonical Abel geometry of `U` is `U.ι`. -/
theorem supplierTowerZero_canonicalAbelGeometry_ι
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree) :
    (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).ι = U.ι := rfl

/-- The projective identification of the canonical Abel geometry of `U` is `U.eQ`. -/
theorem supplierTowerZero_canonicalAbelGeometry_eQ
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree) :
    (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).eQ = U.eQ := rfl

/- Contract check: `supplierTowerZero_signed_of_comparison`, applied at the component, projective identification and
dimension of `supplierTowerZero_canonicalAbelGeometry S R k hdegree U`, gives the signed row
`SupplierTowerZeroSigned S R k hdegree U c` of the zero geometry, from the comparison stated on `U` itself. This check
does not feed `canonicalNormalEuler_comparison`; unit U-L5a-b.2, which applies that theorem at this geometry, carries
the full contract. -/
example {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree)
    (c : s2e_supportedClass R.W₀ (s2e_componentCycle U.ι ℚ) k)
    (hc : a3b4_IsCycleClass R.W₀.hom (s2e_componentCycle U.ι ℚ) k c)
    (hcomparison : ∀ (hpt : IsIntegral (s2c_subscheme U.Q
      ((s2e_s2b_intersectionIdeal k (Finset.univ.erase 0)).comap U.eQ.hom.left)).left),
      letI := hpt
      s2e_normalEuler U.ι k c =
      s2e_classToAbsolute U.Q (s2e_componentCycle (s2c_subschemeι U.Q
        ((s2e_s2b_intersectionIdeal k (Finset.univ.erase 0)).comap U.eQ.hom.left)) ℚ) k
        (relativeCohomologyMap ℚ (2 * k) (normalComponentPointPairIso k U.eQ).inv
          (relativeCohomologyMap ℚ (2 * k) (projectiveNormalSectionPairMap k)
            (normalKernelGlobalThomClass k)))) :
    SupplierTowerZeroSigned S R k hdegree U c := by
  haveI : Smooth U.Q.hom := SmoothOfRelativeDimension.smooth k U.Q.hom
  haveI : IsIntegral (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).W.left :=
    (inferInstance : IsIntegral R.W₀.left)
  haveI : IsProjective (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).W.hom :=
    (inferInstance : IsProjective R.W₀.hom)
  haveI : IsIntegral (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).Q.left :=
    (inferInstance : IsIntegral U.Q.left)
  haveI : IsProjective (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).Q.hom :=
    (inferInstance : IsProjective U.Q.hom)
  haveI : Smooth (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).Q.hom :=
    (inferInstance : Smooth U.Q.hom)
  exact supplierTowerZero_signed_of_comparison
    (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).k hk
    (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).eQ
    (supplierTowerZero_canonicalAbelGeometry S R k hdegree U).ι c hc hcomparison

#print axioms SupplierTower.supplierTowerZero_canonicalAbelGeometry
#print axioms SupplierTower.supplierTowerZero_canonicalAbelGeometry_k
#print axioms SupplierTower.supplierTowerZero_canonicalAbelGeometry_ι
#print axioms SupplierTower.supplierTowerZero_canonicalAbelGeometry_eQ

end HodgeLean.Foundations.Program.SupplierTower
