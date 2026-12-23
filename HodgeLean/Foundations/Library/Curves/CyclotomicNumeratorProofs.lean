module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.CyclotomicNumeratorDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
public import HodgeLean.Foundations.Program.G34Native.IntegralGroupRingAction
public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticSupport
public import HodgeLean.Foundations.Library.Curves.JacobianIntegralDeckSum
public import HodgeLean.Foundations.Library.Curves.JacobianDeckAssignment
public import HodgeLean.Foundations.AbelianQuotient.ScaledProjector

@[expose] public section

noncomputable section
open CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native
namespace GaloisCurveCover

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
theorem cyclotomicNumerator_period_aux {G : Type} [Group G] [Fintype G]
    {r : ℕ} (D : GaloisCurveCover G r) (H : Subgroup G) (χ : H →* ℂˣ)
    (x : HQ (curveJacobian D.C).X 1) (l : abelianPeriodLattice (curveJacobian D.C).X) :
    abelianPeriod (curveJacobian D.C).X (homPullback (D.cyclotomicNumerator H χ).hom 1 x) l =
      abelianPeriod (curveJacobian D.C).X x
        (curveJacobian_mark D.C (integralAction (curvePeriodAction D)
          (MarkedSupplierProjectors.cyclotomicCoefficient H χ)
          ((curveJacobian_mark D.C).symm l))) :=
  curveJacobian_integralDeckSum_period D.C D.holomorphic_action
    (MarkedSupplierProjectors.cyclotomicCoefficient H χ)
    (curveJacobianAlgebraicDeck D.C D.holomorphic_action)
    (curveJacobian_algebraicDeck_pullback D.C D.holomorphic_action) x l

namespace CyclotomicNumeratorProofs

/-- Transport a scaled square along an additive equivalence. -/
theorem transported_square {L M : Type} [AddCommGroup L] [AddCommGroup M]
    (m : L ≃+ M) (a : AddMonoid.End L) (N : ℕ) (h : a * a = N • a) (l : M) :
    m (a (m.symm (m (a (m.symm l))))) = N • m (a (m.symm l)) := by
  rw [m.symm_apply_apply]
  calc
    m (a (a (m.symm l))) = m (N • a (m.symm l)) :=
      congrArg (fun f : AddMonoid.End L => m (f (m.symm l))) h
    _ = N • m (a (m.symm l)) := m.toAddMonoidHom.map_nsmul N (a (m.symm l))

end CyclotomicNumeratorProofs

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
theorem cyclotomicNumerator_sq_aux {G : Type} [Group G] [Fintype G]
    {r : ℕ} (D : GaloisCurveCover G r) (H : Subgroup G) (χ : H →* ℂˣ) :
    (D.cyclotomicNumerator H χ).hom ≫ (D.cyclotomicNumerator H χ).hom =
      (D.cyclotomicNumerator H χ).hom ^ (Nat.card H : ℤ) :=
  AbelianQuotient.hom_square_of_lattice_square _
    ((curveJacobian_mark D.C).toAddMonoidHom.comp
      ((integralAction (curvePeriodAction D)
        (MarkedSupplierProjectors.cyclotomicCoefficient H χ)).comp
        (curveJacobian_mark D.C).symm.toAddMonoidHom))
    (cyclotomicNumerator_period_aux D H χ) (Nat.card H)
    (CyclotomicNumeratorProofs.transported_square (curveJacobian_mark D.C) _ (Nat.card H)
      (MarkedSupplierProjectors.cyclotomicCoefficient_square H χ (curvePeriodAction D)))

end GaloisCurveCover
end HodgeLean.Foundations.Program.G34Native
