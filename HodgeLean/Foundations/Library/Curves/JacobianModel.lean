module

public import HodgeLean.Foundations.Program.G34Native.SaturatedFactorModel
public import HodgeLean.Foundations.AbelianQuotient.Defs

/-! # Projective Jacobians of compact analytic curves -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry Manifold
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct CategoryTheory.MonObj ContDiff
namespace HodgeLean.Foundations
open Program Program.G34Native
variable (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
local instance : Module.Finite ℤ (b3_periodLattice ℂ C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ C) := b3_periodLattice_free

set_option maxHeartbeats 200000 in
/-- The unique integral intersection pairing on the original curve's periods.
Source: Farkas–Kra, Riemann Surfaces, III; `b3_exists_intersectionForm`. -/
def curveIntersection : LinearMap.BilinForm ℤ (b3_periodLattice ℂ C) :=
  (b3_exists_intersectionForm (C := C) (Module.finrank_self ℂ)).choose

set_option maxHeartbeats 200000 in
/-- The selected pairing computes intersection numbers with their original orientation.
Source: Farkas–Kra, III; `b3_exists_intersectionForm`. -/
theorem curveIntersection_spec : b3_IsIntersectionForm ℂ (curveIntersection C) :=
  (b3_exists_intersectionForm (C := C) (Module.finrank_self ℂ)).choose_spec

set_option maxHeartbeats 200000 in
/-- Every other pairing computing those same intersection numbers equals the selected one.
Source: Farkas–Kra, III; `b3_intersectionForm_unique`. -/
theorem curveIntersection_eq (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ C))
    (hQ : b3_IsIntersectionForm ℂ Q) : curveIntersection C = Q :=
  b3_intersectionForm_unique (Module.finrank_self ℂ) _ _ (curveIntersection_spec C) hQ

set_option maxHeartbeats 200000 in
/-- The original integral pairing polarizes the period filtration.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§4.2, 11.1. -/
theorem curveIntersection_riemann :
    b2_IsRiemannForm (b3_periodLattice ℂ C) (b3_periodF ℂ C) (curveIntersection C) :=
  b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) _ (curveIntersection_spec C)

set_option maxHeartbeats 200000 in
/-- The algebraic projective Jacobian constructed from the curve's own period lattice.
Source: Birkenhake–Lange, Theorem 4.5.1 and §11.1; `b5_model`. -/
def curveJacobian : AbelianQuotient.Variety where
  X := b5_model (b3_periodLattice ℂ C) (b3_periodF ℂ C)
    (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
  group := b5_groupObj _ _ _ _ (curveIntersection_riemann C)
  commutative := b5_commutative _ _ _ _ (curveIntersection_riemann C)
  integral := b5_integral _ _ _ _ (curveIntersection_riemann C)
  smooth := b5_smooth _ _ _ _ (curveIntersection_riemann C)
  projective := b5_projective _ _ _ _ (curveIntersection_riemann C)

set_option maxHeartbeats 200000 in
/-- The constructed Jacobian retains the integral periods of the same curve.
Source: Birkenhake–Lange, §§1.1, 11.1; `b5_periodEquiv`. -/
def curveJacobian_mark : b3_periodLattice ℂ C ≃+ b2_abelianLattice (curveJacobian C).X :=
  b5_periodEquiv _ _ _ _ (curveIntersection_riemann C)

set_option maxHeartbeats 200000 in
/-- Its rational H¹ is explicitly marked by characters of those original integral periods.
Source: Birkenhake–Lange, §§1.1–1.2; `abelianPeriodEquiv`. -/
def curveJacobian_h1 : HQ (curveJacobian C).X 1 ≃ₗ[ℚ] (b3_periodLattice ℂ C →+ ℚ) :=
  (abelianPeriodEquiv (curveJacobian C).X).trans (markedCharacters (curveJacobian_mark C))

#print axioms curveIntersection
#print axioms curveIntersection_spec
#print axioms curveIntersection_eq
#print axioms curveIntersection_riemann
#print axioms curveJacobian
#print axioms curveJacobian_mark
#print axioms curveJacobian_h1
end HodgeLean.Foundations
