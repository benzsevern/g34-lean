module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpointDefs
public import HodgeLean.Foundations.Program.G34Native.FundamentalClassIntersectionTransport
public import HodgeLean.Foundations.Program.G34Native.FundamentalClassLocalDegree

/-! # FM-5a: the degree `+1` law of the endpoint lift from its fundamental class

Scope. Claimed: `endpointLift_intersection_of_fundamentalClass`: implication from (a) the singular `H₂` map of the
compact endpoint lift `endpointLift D h` carrying a fundamental class of the printed curve to one of the selected
curve and (b) Poincaré duality on `H₁` of the selected curve (every integral class is the cap product of an integral
`1`-cocycle with its fundamental class) to the conclusion of the theorem
`MarkedReferencePrymEndpointPolarizationProofs.endpointLift_intersection_aux`.
`endpointLift_intersection_of_localClass` replaces binder (a) by the local degree `+1` of `endpointLift D h` at one
point of the printed curve (`homologyMap_fundamentalClass_of_localClass`). Not claimed: the Poincaré duality binder,
or the local degree equation. -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpoint

local notation "e" => markedRootPlumbingExponent
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "C₀" => (GeometricPrymFamily.cover Geo printedCoverBase)
local notation "Data" => MarkedDiagonalIntegralData (markedRootPlumbingChart e) (markedRootPlumbingSelector e)

set_option maxHeartbeats 400000 in
/-- The period marking of a homeomorphism of Galois covers carries the intersection forms when its
`H₂` map carries a fundamental class to a fundamental class, given Poincaré duality on the target.
Source: `intersection_transport_of_fundamentalClass` and `retainedCoverPeriodMark`. -/
theorem retainedCoverPeriodMark_intersection_of_fundamentalClass
    {G : Type} [Group G] {r : ℕ} (F K : GaloisCurveCover G r) (E : F.C ≃ₜ K.C)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ F.C)) (hQ : b3_IsIntersectionForm ℂ Q)
    (R : LinearMap.BilinForm ℤ (b3_periodLattice ℂ K.C)) (hR : b3_IsIntersectionForm ℂ R)
    (wC : Homology ℤ (TopCat.of F.C) 2)
    (hwC : ∀ x : F.C, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wC =
      b6m_surfaceLocalClass ℤ x)
    (wD : Homology ℤ (TopCat.of K.C) 2)
    (hwD : ∀ x : K.C, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wD =
      b6m_surfaceLocalClass ℤ x)
    (hE : homologyMap ℤ 2 (TopCat.ofHom ⟨E, E.continuous⟩) wC = wD)
    (hdual : ∀ u : b6m_H1 K.C,
      ∃ (ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of K.C)) 1)
        (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0),
        Simplicial.capHomologyMap ℤ 1 1 ψ hψ wD = u)
    (x y : b3_periodLattice ℂ F.C) :
    R (retainedCoverPeriodMark (C := F) (D := K) E x)
      (retainedCoverPeriodMark (C := F) (D := K) E y) = Q x y := by
  let P := (b6m_period_comparison F.C).choose
  let S := (b6m_period_comparison K.C).choose
  obtain ⟨u, rfl⟩ := P.surjective x
  obtain ⟨v, rfl⟩ := P.surjective y
  change R (S (b6m_H1Equiv E (P.symm (P u)))) (S (b6m_H1Equiv E (P.symm (P v)))) = Q (P u) (P v)
  rw [P.symm_apply_apply, P.symm_apply_apply]
  exact intersection_transport_of_fundamentalClass E
    P.toLinearMap (b6m_period_comparison F.C).choose_spec
    S.toLinearMap (b6m_period_comparison K.C).choose_spec
    Q hQ R hR wC hwC wD hwD hE hdual u v

set_option maxHeartbeats 400000 in
/-- Implication to the degree `+1` law of the endpoint lift on periods from the fundamental-class
equation of the lift and Poincaré duality on the selected curve.
Source: `intersection_transport_of_fundamentalClass` and `retainedCoverPeriodMark`; Hatcher,
Algebraic Topology, §3.3 (Theorem 3.30, Poincaré duality; naturality of the cap product),
citation not checked against the text. -/
theorem endpointLift_intersection_of_fundamentalClass (D : Data) (h : MatchingMonodromy D)
    (wC : Homology ℤ (TopCat.of (C₀).C) 2)
    (hwC : ∀ x : (C₀).C, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wC =
      b6m_surfaceLocalClass ℤ x)
    (wD : Homology ℤ (TopCat.of ((Geo).cover (index D)).C) 2)
    (hwD : ∀ x : ((Geo).cover (index D)).C,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wD =
        b6m_surfaceLocalClass ℤ x)
    (hE : homologyMap ℤ 2 (TopCat.ofHom ⟨(endpointLift D h).val,
      (endpointLift D h).val.continuous⟩) wC = wD)
    (hdual : ∀ u : b6m_H1 ((Geo).cover (index D)).C,
      ∃ (ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of ((Geo).cover (index D)).C)) 1)
        (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0),
        Simplicial.capHomologyMap ℤ 1 1 ψ hψ wD = u)
    (x y : b3_periodLattice ℂ (C₀).C) :
    ((Geo).factor (index D)).intersection
        (retainedCoverPeriodMark (endpointLift D h).val x)
        (retainedCoverPeriodMark (endpointLift D h).val y) =
      ((Geo).factor printedCoverBase).intersection x y := by
  exact retainedCoverPeriodMark_intersection_of_fundamentalClass _ _ (endpointLift D h).val
    _ ((Geo).factor printedCoverBase).intersection_spec
    _ ((Geo).factor (index D)).intersection_spec
    wC hwC wD hwD hE hdual x y

set_option maxHeartbeats 400000 in
/-- The period marking of a homeomorphism of Galois covers carries the intersection forms when its
local degree is `+1` at one point, given Poincaré duality on the target.
Source: `retainedCoverPeriodMark_intersection_of_fundamentalClass`,
`homologyMap_fundamentalClass_of_localClass` and `b6m_surface_absoluteOrientation`. -/
theorem retainedCoverPeriodMark_intersection_of_localClass
    {G : Type} [Group G] {r : ℕ} (F K : GaloisCurveCover G r) (E : F.C ≃ₜ K.C)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ F.C)) (hQ : b3_IsIntersectionForm ℂ Q)
    (R : LinearMap.BilinForm ℤ (b3_periodLattice ℂ K.C)) (hR : b3_IsIntersectionForm ℂ R)
    (x₀ : F.C)
    (hx₀ : relativeHomologyMap ℤ 2
      (imagePointPairMap (TopCat.ofHom ⟨E, E.continuous⟩) E.injective x₀)
      (b6m_surfaceLocalClass ℤ x₀) = b6m_surfaceLocalClass ℤ (E x₀))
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
  obtain ⟨wC, hwC⟩ := b6m_surface_absoluteOrientation ℤ (C := F.C)
  obtain ⟨wD, hwD⟩ := b6m_surface_absoluteOrientation ℤ (C := K.C)
  exact retainedCoverPeriodMark_intersection_of_fundamentalClass F K E Q hQ R hR wC hwC wD hwD
    (homologyMap_fundamentalClass_of_localClass E wC hwC wD hwD x₀ hx₀) (hdual wD hwD) x y

set_option maxHeartbeats 400000 in
/-- Implication to the degree `+1` law of the endpoint lift on periods from the local degree `+1`
of the lift at one point and Poincaré duality on the selected curve.
Source: `retainedCoverPeriodMark_intersection_of_localClass`; Hatcher, Algebraic Topology (2002),
§3.3 (Theorem 3.26 and Theorem 3.30), citation not checked against the text. -/
theorem endpointLift_intersection_of_localClass (D : Data) (h : MatchingMonodromy D)
    (x₀ : (C₀).C)
    (hx₀ : relativeHomologyMap ℤ 2
      (imagePointPairMap (TopCat.ofHom ⟨(endpointLift D h).val,
        (endpointLift D h).val.continuous⟩) (endpointLift D h).val.injective x₀)
      (b6m_surfaceLocalClass ℤ x₀) = b6m_surfaceLocalClass ℤ ((endpointLift D h).val x₀))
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
  exact retainedCoverPeriodMark_intersection_of_localClass _ _ (endpointLift D h).val
    _ ((Geo).factor printedCoverBase).intersection_spec
    _ ((Geo).factor (index D)).intersection_spec
    x₀ hx₀ hdual x y

#print axioms retainedCoverPeriodMark_intersection_of_fundamentalClass
#print axioms endpointLift_intersection_of_fundamentalClass
#print axioms retainedCoverPeriodMark_intersection_of_localClass
#print axioms endpointLift_intersection_of_localClass

end HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpoint
