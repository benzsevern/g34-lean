module

public import HodgeLean.Foundations.Library.Families.RelativeFibreExpTimeOneProofs
public import HodgeLean.Foundations.Library.Families.SmoothPullbackCenteredSheet

/-! # The time-one coordinate of the relative fibre exponential

The identity-centered étale sheet, the ambient analytic local multiplication and its
agreement on actual fibres give a joint time-one coordinate for the fibre exponential
over a continuous pullback.
-/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory Set Metric TopologicalSpace
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeFibreExpTimeOne

open RelativeTorusExponential (fibreExp pointInPullback)
open RelativeDegreeOnePeriodCoordinates (fibreDimension)
open SmoothPullbackAtlas (AnalyticPullback IsEtaleCoordinateChart)

/-- The identity-centered sheet gives a complex frame in which the fibre-exponential
coordinate has vertical derivative the identity at zero.
Source: Relative exponential charts along the zero section, §2, unit 3. -/
theorem exists_normalized_fibreExp_frame_of_etaleSheet
    {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    {r : ℕ} (W : M.left.Opens) (V : A.total.left.Opens)
    (coord : Fin r → Γ(A.total.left, V))
    (hcoord : IsEtaleCoordinateChart (relTorus_totalProj M A) W V coord)
    (e : OpenPartialHomeomorph (AnalyticPullback (relTorus_totalProj M A) q)
      (B × (Fin r → ℂ)))
    (hsection : ∀ b, pointInPullback A q b 1 ∈ e.source)
    (he : ∀ y ∈ e.source, y.1.2 ∈ Point.overOpen V ∧
      e y = (y.1.1, fun i ↦ Point.evaluate V (coord i) y.1.2 -
        Point.evaluate V (coord i) (pointInPullback A q y.1.1 1).1.2)) :
    ∃ frame : ∀ b, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ),
      ∀ b, HasFDerivAt
        (fun v ↦ (e (pointInPullback A q b (fibreExp A (q b) (hP b) (frame b v)))).2)
        (ContinuousLinearMap.id ℂ (Fin r → ℂ)) 0 :=
  exists_normalized_fibreExp_frame_of_etaleSheet_aux A q hP W V coord hcoord e hsection he

/-- An ambient analytic multiplication gives an analytic time-one map by integrating
its vertical field through zero for every sufficiently small parameter and velocity.
Source: Relative exponential charts along the zero section, §2, unit 3. -/
theorem exists_analytic_timeOne_of_verticalField
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (law : P × (E × E) → E) (a₀ : P) (S : ℝ) (hS : 0 < S)
    (hLaw : AnalyticOnNhd ℂ law (ball a₀ S ×ˢ (ball 0 S ×ˢ ball 0 S))) :
    ∃ (δ T : ℝ), 0 < δ ∧ δ ≤ S ∧ 1 < T ∧
      ∃ F : (P × E) × ℂ → E, IsTimeOneFlow law a₀ S δ T F :=
  exists_analytic_timeOne_of_verticalField_aux law a₀ S hS hLaw

/-- On a smaller pullback window, the normalized literal fibre exponential lies inside
the centered sheet and has the ambient time-one coordinate. The multiplication identity
is only used at coefficient values of actual fibres.
Source: Relative exponential charts along the zero section, §2, unit 3. -/
theorem fibreExp_eq_timeOne_on_pullback_window
    {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) {r m : ℕ}
    (e : OpenPartialHomeomorph (AnalyticPullback (relTorus_totalProj M A) q)
      (B × (Fin r → ℂ)))
    (frame : ∀ b, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ))
    (hzero : ∀ b, pointInPullback A q b 1 ∈ e.source ∧ e (pointInPullback A q b 1) = (b, 0))
    (hnormal : ∀ b, HasFDerivAt
      (fun v ↦ (e (pointInPullback A q b (fibreExp A (q b) (hP b) (frame b v)))).2)
      (ContinuousLinearMap.id ℂ (Fin r → ℂ)) 0)
    (c : B → (Fin m → ℂ)) (hc : Continuous c) (b₀ : B)
    (law : (Fin m → ℂ) × ((Fin r → ℂ) × (Fin r → ℂ)) → (Fin r → ℂ))
    (S δ T : ℝ) (hδ : 0 < δ) (hδS : δ ≤ S) (hT : 1 < T)
    (hLaw : AnalyticOnNhd ℂ law (ball (c b₀) S ×ˢ (ball 0 S ×ˢ ball 0 S)))
    (hmul : ∀ b, c b ∈ ball (c b₀) S → ∀ x ∈ ball (0 : Fin r → ℂ) S,
      ∀ y ∈ ball (0 : Fin r → ℂ) S, ∃ X Y : ComplexPoint (b1_complexFiber A (q b)).total,
        pointInPullback A q b X ∈ e.source ∧ e (pointInPullback A q b X) = (b, x) ∧
        pointInPullback A q b Y ∈ e.source ∧ e (pointInPullback A q b Y) = (b, y) ∧
        pointInPullback A q b (X * Y) ∈ e.source ∧
        e (pointInPullback A q b (X * Y)) = (b, law (c b, (x, y))))
    (F : ((Fin m → ℂ) × (Fin r → ℂ)) × ℂ → (Fin r → ℂ))
    (hF : IsTimeOneFlow law (c b₀) S δ T F) :
    ∃ (U : Opens B) (_ : b₀ ∈ U) (ε : ℝ), 0 < ε ∧ ε ≤ δ ∧
      MapsTo c U (ball (c b₀) δ) ∧ ∀ b : U, ∀ v ∈ ball (0 : Fin r → ℂ) ε,
        let z := pointInPullback A q b (fibreExp A (q b) (hP b) (frame b v))
        z ∈ e.source ∧ e z = ((b : B), F ((c b, v), 1)) :=
  fibreExp_eq_timeOne_on_pullback_window_aux A q hP e frame hzero hnormal c hc b₀ law S δ T hδ hδS hT hLaw hmul F hF

#print axioms exists_normalized_fibreExp_frame_of_etaleSheet
#print axioms exists_analytic_timeOne_of_verticalField
#print axioms fibreExp_eq_timeOne_on_pullback_window

end HodgeLean.Foundations.Library.Families.RelativeFibreExpTimeOne
