module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpointFundamentalClass
public import HodgeLean.Foundations.Program.G34Native.HolomorphicLiftOrientation

/-! # FM-5a sub-statement 1 (`hE`): the endpoint lift has degree `+1`

Scope. Claimed, for every diagonal datum `D` and `h : MatchingMonodromy D`:
(1c) `moveHomotopy`, `move_localClass`: the sphere move `move e t` is homotopic to the identity
through the ambient isotopy `ambient e` along `path e t`, so it preserves every local orientation
class of the sphere; (1b) `endpointLift_localClass`: `endpointLift D h` preserves the local
orientation class at a point over an unbranched value, where both cover maps are injective and open
with nonzero derivative; (1a) `endpointLift_fundamentalClass_sign`: it carries a fundamental class of
the printed curve to `±` a fundamental class of the selected curve; `hE`,
`endpointLift_fundamentalClass`: the sign is `+1`. With these, the theorem
`MarkedReferencePrymEndpointPolarizationProofs.endpointLift_intersection_aux` follows from Poincaré
duality on `H₁` of the selected curve alone (`endpointLift_intersection_of_poincareDuality`).
Not claimed: Poincaré duality (FM-5a sub-statement 2). -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpoint

open MarkedReferencePrymMotion (path ambient move)
open HolomorphicLiftOrientation

local notation "e" => markedRootPlumbingExponent
local notation "Slit" => marked_smoothing_domain (markedRootPlumbingChart e)
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "C₀" => (GeometricPrymFamily.cover Geo printedCoverBase)
local notation "Data" => MarkedDiagonalIntegralData (markedRootPlumbingChart e) (markedRootPlumbingSelector e)

section SphereMove

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- (1c) The sphere move at a slit parameter is homotopic to the identity: follow the ambient
isotopy along the slit path from the printed parameter, where it is the identity.
Source: `MarkedReferencePrymMotion.ambient` (normalized at `markedPlumbingBaseReference e`) and
`MarkedReferencePrymMotion.path`. -/
def moveHomotopy (t : Slit) :
    ContinuousMap.Homotopy (ContinuousMap.id (OnePoint ℂ)) ⟨move e t, (move e t).continuous⟩ where
  toFun q := ((ambient e).val (path e t q.1, q.2)).2
  continuous_toFun := continuous_snd.comp ((ambient e).val.continuous.comp
    (((path e t).continuous.comp continuous_fst).prodMk continuous_snd))
  map_zero_left z := by
    change ((ambient e).val (path e t 0, z)).2 = z
    rw [(path e t).source, (ambient e).property.2.1]
  map_one_left z := by
    change ((ambient e).val (path e t 1, z)).2 = move e t z
    rw [(path e t).target]
    rfl

/-- (1c) The sphere move preserves every local orientation class of the sphere.
Source: `moveHomotopy` and `HolomorphicLiftOrientation.surfaceLocalClass_homotopic_id`. -/
theorem move_localClass (t : Slit) (y : OnePoint ℂ) :
    relativeHomologyMap ℤ 2
      (imagePointPairMap (TopCat.ofHom ⟨move e t, (move e t).continuous⟩) (move e t).injective y)
      (b6m_surfaceLocalClass ℤ y) = b6m_surfaceLocalClass ℤ (move e t y) :=
  surfaceLocalClass_homotopic_id (move e t) ⟨moveHomotopy t⟩ y

/-- The sphere move carries unbranched values of the printed curve to unbranched values of the
selected curve.
Source: `puncturedMove` and `puncturedMove_val`. -/
theorem move_unbranched (D : Data) (y : OnePoint ℂ) (hy : y ∉ Set.range (C₀).branch) :
    move e (anchor D) y ∉ Set.range ((Geo).cover (index D)).branch := by
  have hmem := (puncturedMove (anchor D) ⟨y, hy⟩).2
  rw [puncturedMove_val] at hmem
  exact hmem

set_option maxHeartbeats 400000 in
/-- (1b) The endpoint lift preserves the local orientation class at some point of the printed
curve (any point over an unbranched value).
Source: `HolomorphicLiftOrientation.cover_lift_localClass`, `endpointLift` (it covers
`move e (anchor D)`), `move_unbranched` and `move_localClass`. -/
theorem endpointLift_localClass (D : Data) (h : MatchingMonodromy D) :
    ∃ x₀ : (C₀).C, relativeHomologyMap ℤ 2
      (imagePointPairMap (TopCat.ofHom ⟨(endpointLift D h).val,
        (endpointLift D h).val.continuous⟩) (endpointLift D h).val.injective x₀)
      (b6m_surfaceLocalClass ℤ x₀) = b6m_surfaceLocalClass ℤ ((endpointLift D h).val x₀) :=
  cover_lift_localClass _ _ (endpointLift D h).val (move e (anchor D))
    (endpointLift D h).property.1 (move_unbranched D) (move_localClass (anchor D))

set_option maxHeartbeats 400000 in
/-- The period marking of a homeomorphism of Galois covers lifting a sphere homeomorphism that
preserves the local orientation classes and the unbranched values carries the intersection forms,
given Poincaré duality on the target.
Source: `HolomorphicLiftOrientation.cover_lift_localClass` and
`retainedCoverPeriodMark_intersection_of_localClass`. -/
theorem retainedCoverPeriodMark_intersection_of_move
    {G : Type} [Group G] [Finite G] {r : ℕ} (F K : GaloisCurveCover G r) (E : F.C ≃ₜ K.C)
    (m : OnePoint ℂ ≃ₜ OnePoint ℂ) (hcomm : ∀ z, K.map (E z) = m (F.map z))
    (hbr : ∀ y, y ∉ Set.range F.branch → m y ∉ Set.range K.branch)
    (hm : ∀ y, relativeHomologyMap ℤ 2
      (imagePointPairMap (TopCat.ofHom ⟨m, m.continuous⟩) m.injective y)
      (b6m_surfaceLocalClass ℤ y) = b6m_surfaceLocalClass ℤ (m y))
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ F.C)) (hQ : b3_IsIntersectionForm ℂ Q)
    (R : LinearMap.BilinForm ℤ (b3_periodLattice ℂ K.C)) (hR : b3_IsIntersectionForm ℂ R)
    (hdual : ∀ wD : Homology ℤ (TopCat.of K.C) 2,
      (∀ x : K.C, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wD =
          b6m_surfaceLocalClass ℤ x) →
      ∀ u : b6m_H1 K.C,
        ∃ (ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of K.C)) 1)
          (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0),
          Simplicial.capHomologyMap ℤ 1 1 ψ hψ wD = u)
    (x y : b3_periodLattice ℂ F.C) :
    R (retainedCoverPeriodMark (C := F) (D := K) E x)
      (retainedCoverPeriodMark (C := F) (D := K) E y) = Q x y := by
  obtain ⟨x₀, hx₀⟩ := cover_lift_localClass F K E m hcomm hbr hm
  exact retainedCoverPeriodMark_intersection_of_localClass F K E Q hQ R hR x₀ hx₀ hdual x y

end SphereMove

set_option maxHeartbeats 400000 in
/-- (1a) The endpoint lift carries a fundamental class of the printed curve to `±` a fundamental
class of the selected curve.
Source: `HolomorphicLiftOrientation.homologyMap_fundamentalClass_sign`. -/
theorem endpointLift_fundamentalClass_sign (D : Data) (h : MatchingMonodromy D)
    (wC : Homology ℤ (TopCat.of (C₀).C) 2)
    (hwC : ∀ x : (C₀).C, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wC =
      b6m_surfaceLocalClass ℤ x)
    (wD : Homology ℤ (TopCat.of ((Geo).cover (index D)).C) 2)
    (hwD : ∀ x : ((Geo).cover (index D)).C,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wD =
        b6m_surfaceLocalClass ℤ x) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ homologyMap ℤ 2 (TopCat.ofHom ⟨(endpointLift D h).val,
      (endpointLift D h).val.continuous⟩) wC = ε • wD :=
  homologyMap_fundamentalClass_sign (endpointLift D h).val wC hwC wD hwD

set_option maxHeartbeats 400000 in
/-- `hE` (FM-5a sub-statement 1): the endpoint lift carries a fundamental class of the printed
curve to the fundamental class of the selected curve, so it has degree `+1`.
Source: `endpointLift_localClass` and `homologyMap_fundamentalClass_of_localClass`; Hatcher,
Algebraic Topology (2002), §3.3 (Theorem 3.26), citation not checked against the text. -/
theorem endpointLift_fundamentalClass (D : Data) (h : MatchingMonodromy D)
    (wC : Homology ℤ (TopCat.of (C₀).C) 2)
    (hwC : ∀ x : (C₀).C, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wC =
      b6m_surfaceLocalClass ℤ x)
    (wD : Homology ℤ (TopCat.of ((Geo).cover (index D)).C) 2)
    (hwD : ∀ x : ((Geo).cover (index D)).C,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wD =
        b6m_surfaceLocalClass ℤ x) :
    homologyMap ℤ 2 (TopCat.ofHom ⟨(endpointLift D h).val,
      (endpointLift D h).val.continuous⟩) wC = wD := by
  obtain ⟨x₀, hx₀⟩ := endpointLift_localClass D h
  exact homologyMap_fundamentalClass_of_localClass (endpointLift D h).val wC hwC wD hwD x₀ hx₀

set_option maxHeartbeats 400000 in
/-- Implication to the degree `+1` law of the endpoint lift on periods (the conclusion of
`MarkedReferencePrymEndpointPolarizationProofs.endpointLift_intersection_aux`) from Poincaré
duality on `H₁` of the selected curve alone.
Source: `retainedCoverPeriodMark_intersection_of_move`, `move_unbranched` and `move_localClass`. -/
theorem endpointLift_intersection_of_poincareDuality (D : Data) (h : MatchingMonodromy D)
    (hdual : ∀ wD : Homology ℤ (TopCat.of ((Geo).cover (index D)).C) 2,
      (∀ x : ((Geo).cover (index D)).C,
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wD =
          b6m_surfaceLocalClass ℤ x) →
      ∀ u : b6m_H1 ((Geo).cover (index D)).C,
        ∃ (ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of ((Geo).cover (index D)).C)) 1)
          (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0),
          Simplicial.capHomologyMap ℤ 1 1 ψ hψ wD = u)
    (x y : b3_periodLattice ℂ (C₀).C) :
    ((Geo).factor (index D)).intersection
        (retainedCoverPeriodMark (endpointLift D h).val x)
        (retainedCoverPeriodMark (endpointLift D h).val y) =
      ((Geo).factor printedCoverBase).intersection x y := by
  exact retainedCoverPeriodMark_intersection_of_move _ _ (endpointLift D h).val (move e (anchor D))
    (endpointLift D h).property.1 (move_unbranched D) (move_localClass (anchor D))
    _ ((Geo).factor printedCoverBase).intersection_spec
    _ ((Geo).factor (index D)).intersection_spec hdual x y

#print axioms move_localClass
#print axioms endpointLift_localClass
#print axioms endpointLift_fundamentalClass_sign
#print axioms endpointLift_fundamentalClass
#print axioms retainedCoverPeriodMark_intersection_of_move
#print axioms endpointLift_intersection_of_poincareDuality

end HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpoint
