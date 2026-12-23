module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianPointPushProofs
public import HodgeLean.Foundations.Program.G34Native.PeripheralPointPushCocycle

@[expose] public section

noncomputable section

/-! Implication from signed local cocycle values on the cellular basis to the
inverse meridian matrix in the selected coordinates. -/

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open Topology HodgeLean.Foundations.Library.Hurwitz
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native

open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlits (poweredSlitConjugator)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseMeridianMotion (referenceMeridianEndpoint powered_meridian_endpoint_interval_word)
open MarkedPlumbingAtlasDefs (plumbingLeft plumbingRight)
open HodgeLean.Foundations.Program

set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "V" => Fin 6 → ParabolicK

/-- Evaluate the inverse point push on a marked lasso of the reference fibre.
Source: G34 v1.5, §8(ii), Lemmas 8.1 and 8.2 and Appendix A;
Dettweiler–Wewers (2006), §2, Lemma 2.2 and Theorem 2.5. -/
theorem point_push_cocycle_on_lasso
    (j : Fin 17) (t : Fin 20)
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (lasso : Π) (hmark : lasso = poweredAppendixClasses t) :
    let w := (poweredSlitConjugator poweredAppendixClasses j t)⁻¹
    ∃ lifted : Π, referenceMeridianEndpoint j lifted = lasso ∧
      u lifted = u w + (ρ w).toAdd
        (u (poweredAppendixClasses t) + (ρ (poweredAppendixClasses t)).toAdd (u (w⁻¹))) :=
  point_push_cocycle_on_lasso_aux j t ρ u hu lasso hmark

example
    (j : Fin 17) (t : Fin 20)
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (lasso : Π) (hmark : lasso = poweredAppendixClasses t) :
    let w := (poweredSlitConjugator poweredAppendixClasses j t)⁻¹
    ∃ lifted : Π, referenceMeridianEndpoint j lifted = lasso ∧
      u lifted = u w + (ρ w).toAdd
        (u (poweredAppendixClasses t) + (ρ (poweredAppendixClasses t)).toAdd (u (w⁻¹))) := by
  let left : Fin 20 := Fin.ofNat 20 (plumbingLeft j - 1)
  let right : Fin 20 := Fin.ofNat 20 (plumbingRight j - 1)
  have hconj (s : Fin 20) :
      (poweredSlitConjugator poweredAppendixClasses j s)⁻¹ =
        if left ≤ s ∧ s ≤ right then
          peripheralIntervalProduct poweredAppendixClasses left right ^ markedRootPlumbingExponent j
        else 1 := by
    by_cases hs : left ≤ s ∧ s ≤ right
    · simp only [poweredSlitConjugator, left, right, ite_eq_left hs, inv_inv]
    · simp only [poweredSlitConjugator, left, right, ite_eq_right hs, inv_one]
  have hword (s : Fin 20) :
      let w := if left ≤ s ∧ s ≤ right then
        peripheralIntervalProduct poweredAppendixClasses left right ^ markedRootPlumbingExponent j
        else 1
      referenceMeridianEndpoint j (poweredAppendixClasses s) =
        w⁻¹ * poweredAppendixClasses s * w := by
    dsimp only
    rw [← hconj s, inv_inv]
    exact powered_meridian_endpoint_interval_word j s
  simpa only [hconj, peripheralIntervalProduct] using
    peripheral_interval_cocycle (referenceMeridianEndpoint j) ρ u hu poweredAppendixClasses
      left right (markedRootPlumbingExponent j) t lasso hmark hword

end HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry

open MarkedReferencePrymEndpoint (anchor boundaryAnchor comparison index MatchingMonodromy)

open MarkedReferencePrymMeridian (marking marked_reference_prym_meridian_of_comparison)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlits (poweredSlitConjugator)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseMeridianMotion (referenceMeridianEndpoint powered_meridian_endpoint_interval_word)
open HodgeLean.Foundations.WeilHermitian HodgeLean.Foundations.Program

set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "V" => Fin 6 → ParabolicK

set_option maxHeartbeats 400000 in
/-- Normalize the crossed-cocycle value of the inverse point push on a marked lasso
to the signed meridian parameters. The inverse powered interval word acts trivially
through the printed tuple, and its cocycle value contributes the interval increment
with coefficient minus the centre order.
Source: G34 v1.5, §8(ii), Lemmas 7.2 and 8.2 and Appendix A (the interval and
return-period table); Dettweiler–Wewers (2006), §2, Lemma 2.2. -/
theorem point_push_meridian_parameters
    (j : Fin 17) (i : Fin 4 ⊕ Fin 4)
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v)
    (hval : ∀ t, u (poweredAppendixClasses t) =
      pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t)
    (t : Fin 20) :
    let δ := poweredAppendixClasses t
    let w := (poweredSlitConjugator poweredAppendixClasses j t)⁻¹
    u w + (ρ w).toAdd (u δ + (ρ δ).toAdd (u w⁻¹)) =
      pc_c printedParabolicTuple (meridianParameters j i) t :=
  point_push_meridian_parameters_aux j i ρ u hu hρ hval t

set_option maxHeartbeats 400000 in
example
    (j : Fin 17) (i : Fin 4 ⊕ Fin 4)
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v)
    (hval : ∀ t, u (poweredAppendixClasses t) =
      pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t)
    (t : Fin 20) :
    let δ := poweredAppendixClasses t
    let w := (poweredSlitConjugator poweredAppendixClasses j t)⁻¹
    u w + (ρ w).toAdd (u δ + (ρ δ).toAdd (u w⁻¹)) =
      pc_c printedParabolicTuple (meridianParameters j i) t :=
  point_push_meridian_parameters j i ρ u hu hρ hval t

set_option maxHeartbeats 400000 in
/-- Recover the inverse braid action from measured cocycle values on the
selected cellular basis. Equality of local values gives equality modulo
the local fixed spaces, and the quadratic action extends the columns.
Source: G34 v1.5, Proposition 7.1, Lemmas 7.2 and 8.2, and Appendix A;
`printed_interval_cycle_displacement` and `transport_quadratic`. -/
theorem marked_reference_prym_braid_of_cellular_values
    (D : MarkedDiagonalIntegralData (markedRootPlumbingChart markedRootPlumbingExponent)
      (markedRootPlumbingSelector markedRootPlumbingExponent))
    (h : MatchingMonodromy D) (c : Fin 17 → ℕ) (rev : Bool)
    (R : (FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint)) →*
      Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK) (j : Fin 17)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F))
    (L : CompactLift F hF j)
    (hR : R ((markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop
            (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹ = (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j))
    (p : (Fin 4 ⊕ Fin 4) → pc_Z printedParabolicTuple)
    (hp : ∀ i,
      markedReferencePrymRationalCoordinates (comparison D h
        ((MarkedReferencePrymMotion.transport (a := index D) (b := index D) (atAnchor D hr href L).val (atAnchor D hr href L).property)
        ((comparison D h).symm
        ((WithJ.equiv
        (⟨(markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J,
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J_sq⟩
        : {T : Module.End ℚ
        (HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).X 1)
        // T ∘ₗ T = (-3 : ℚ) • LinearMap.id})
        (markedPrymBasisCycle i)))))) =
        printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i)))
    (hvalues : ∀ i t, pc_c printedParabolicTuple (p i).val t =
      pc_c printedParabolicTuple (meridianParameters j i) t) :
    ∀ y,
      markedReferencePrymRationalCoordinates (comparison D h
        ((MarkedReferencePrymMotion.transport (a := index D) (b := index D) (atAnchor D hr href L).val (atAnchor D hr href L).property) y)) =
        Matrix.toLin' (R ((markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop
            (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹) (markedReferencePrymRationalCoordinates (comparison D h y)) :=
  marked_reference_prym_braid_of_cellular_values_aux D h c rev R j hr href F hF L hR p hp hvalues

set_option maxHeartbeats 400000 in
example
    (D : MarkedDiagonalIntegralData (markedRootPlumbingChart markedRootPlumbingExponent)
      (markedRootPlumbingSelector markedRootPlumbingExponent))
    (h : MatchingMonodromy D) (c : Fin 17 → ℕ) (rev : Bool)
    (R : (FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint)) →*
      Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK) (j : Fin 17)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F))
    (L : CompactLift F hF j)
    (hR : R ((markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop
            (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹ = (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j))
    (p : (Fin 4 ⊕ Fin 4) → pc_Z printedParabolicTuple)
    (hp : ∀ i,
      markedReferencePrymRationalCoordinates (comparison D h
        ((MarkedReferencePrymMotion.transport (a := index D) (b := index D) (atAnchor D hr href L).val (atAnchor D hr href L).property)
        ((comparison D h).symm
        ((WithJ.equiv
        (⟨(markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J,
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J_sq⟩
        : {T : Module.End ℚ
        (HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).X 1)
        // T ∘ₗ T = (-3 : ℚ) • LinearMap.id})
        (markedPrymBasisCycle i)))))) =
        printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i)))
    (hvalues : ∀ i t, pc_c printedParabolicTuple (p i).val t =
      pc_c printedParabolicTuple (meridianParameters j i) t) :
    ∀ y,
      markedReferencePrymRationalCoordinates (comparison D h
        ((MarkedReferencePrymMotion.transport (a := index D) (b := index D) (atAnchor D hr href L).val (atAnchor D hr href L).property) y)) =
        Matrix.toLin' (R ((markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop
            (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹) (markedReferencePrymRationalCoordinates (comparison D h y)) :=
  marked_reference_prym_braid_of_cellular_values D h c rev R j hr href F hF L hR p hp hvalues

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry
