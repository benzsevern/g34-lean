module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMeridianProofs

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMeridian

open MarkedReferencePrymEndpoint (anchor boundaryAnchor comparison index MatchingMonodromy)

local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "C(" a ")" => (GeometricPrymFamily.cover Geo a)
local notation "I" => (Fin 4 ⊕ Fin 4)
local notation "Braid" => (FundamentalGroup _
  (marked_plumbing_configuration marked_plumbing_basepoint))
local notation "point(" D ")" => (boundaryAnchor D)
local notation "vhs(" D ", " j ")" =>
  (boundary_monodromy (MarkedDiagonalIntegralDataOf.variation D)
    (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j)
local notation "beta(" D ", " c ", " rev ")" =>
  (markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
local notation "loop(" D ", " j ")" =>
  (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk
      (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j)))

/-! Implication from geometric meridian comparisons to rational VHS transport
in the endpoint marking. -/

set_option maxHeartbeats 400000 in
/-- Compose the VHS-to-Prym transport square with the inverse braid action at one meridian.
Source: `MarkedReferencePrymEndpoint.comparison`, `MarkedReferencePrymMotion.transport`
and `marked_phi_reference_torus_braid_meridian`. -/
theorem marked_reference_prym_meridian_of_comparison
    (D : Data) (h : MatchingMonodromy D) (c : Fin 17 → ℕ) (rev : Bool)
    (R : Braid →* Matrix I I ParabolicK) (j : Fin 17)
    (E : C(index D).C ≃ₜ C(index D).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (hflat : ∀ x,
      D.compare point(D) D.reference_pos (vhs(D, j) x) =
        MarkedReferencePrymMotion.transport (a := index D) (b := index D) E hE (D.compare point(D) D.reference_pos x))
    (hbraid : ∀ y,
      markedReferencePrymRationalCoordinates
        (comparison D h (MarkedReferencePrymMotion.transport (a := index D) (b := index D) E hE y)) =
      Matrix.toLin' (R (beta(D, c, rev) (loop(D, j)))⁻¹)
        (markedReferencePrymRationalCoordinates (comparison D h y))) :
    ∀ x, marking D h (vhs(D, j) x) =
      Matrix.toLin' (R (beta(D, c, rev) (loop(D, j)))⁻¹) (marking D h x) :=
  marked_reference_prym_meridian_of_comparison_aux D h c rev R j E hE hflat hbraid

set_option maxHeartbeats 400000 in
example
    (D : Data) (h : MatchingMonodromy D) (c : Fin 17 → ℕ) (rev : Bool)
    (R : Braid →* Matrix I I ParabolicK) (j : Fin 17)
    (E : C(index D).C ≃ₜ C(index D).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (hflat : ∀ x,
      D.compare point(D) D.reference_pos (vhs(D, j) x) =
        MarkedReferencePrymMotion.transport (a := index D) (b := index D) E hE (D.compare point(D) D.reference_pos x))
    (hbraid : ∀ y,
      markedReferencePrymRationalCoordinates
        (comparison D h (MarkedReferencePrymMotion.transport (a := index D) (b := index D) E hE y)) =
      Matrix.toLin' (R (beta(D, c, rev) (loop(D, j)))⁻¹)
        (markedReferencePrymRationalCoordinates (comparison D h y))) :
    ∀ x, marking D h (vhs(D, j) x) =
      Matrix.toLin' (R (beta(D, c, rev) (loop(D, j)))⁻¹) (marking D h x) :=
  marked_reference_prym_meridian_of_comparison D h c rev R j E hE hflat hbraid

#print axioms marked_reference_prym_meridian_of_comparison

end HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMeridian
