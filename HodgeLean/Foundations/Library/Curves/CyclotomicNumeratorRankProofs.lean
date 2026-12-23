module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.CyclotomicNumerator
import HodgeLean.Foundations.Library.Curves.CyclotomicNumeratorProofs
public import HodgeLean.Foundations.Library.Representation.PrimitiveCyclicProjector
public import HodgeLean.Foundations.AbelianQuotient.ScaledProjectorRank

/-! # Proof of the rational `H¹` dimension of the cyclotomic numerator image -/

noncomputable section

open CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native
namespace GaloisCurveCover

namespace CyclotomicNumeratorRank

/-- Conjugating an additive endomorphism by an additive equivalence keeps the rank of its
integral image. -/
private theorem finrank_range_conj {L M : Type} [AddCommGroup L] [AddCommGroup M]
    (m : L ≃+ M) (a : L →+ L) :
    Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap
      (m.toAddMonoidHom.comp (a.comp m.symm.toAddMonoidHom)))) =
      Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap a)) := by
  let e : L ≃ₗ[ℤ] M := m.toIntLinearEquiv
  have hcomp : AddMonoidHom.toIntLinearMap (m.toAddMonoidHom.comp (a.comp m.symm.toAddMonoidHom)) =
      (e : L →ₗ[ℤ] M) ∘ₗ (AddMonoidHom.toIntLinearMap a ∘ₗ (e.symm : M →ₗ[ℤ] L)) := rfl
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ e.symm.range,
    LinearEquiv.finrank_map_eq]

end CyclotomicNumeratorRank

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The rational `H¹` of the cyclotomic numerator image has dimension `φ(m) · dim V^{H, χ}`. -/
public theorem finrank_HQ_one_image_cyclotomicNumerator_aux {G : Type} [Group G] [Fintype G]
    {r : ℕ} (D : GaloisCurveCover G r) (H : Subgroup G) (χ : H →* ℂˣ) :
    Module.finrank ℚ
        (HQ (AbelianQuotient.imageSubvariety (D.cyclotomicNumerator H χ)).B.X 1) =
      (orderOf χ).totient *
        Module.finrank ℂ (rfd_eigen (MarkedSupplierProjectors.periodRep D) H χ) := by
  let m := curveJacobian_mark D.C
  let a := integralAction (curvePeriodAction D) (MarkedSupplierProjectors.cyclotomicCoefficient H χ)
  letI : Module.Finite ℤ (b3_periodLattice ℂ D.C) :=
    Module.Finite.equiv m.symm.toIntLinearEquiv
  letI : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free
  have h1 := AbelianQuotient.finrank_HQ_one_imageSubvariety_of_scaled_projector
    (D.cyclotomicNumerator H χ) (m.toAddMonoidHom.comp (a.comp m.symm.toAddMonoidHom))
    (cyclotomicNumerator_period D H χ) (Nat.card H)
    (CyclotomicNumeratorProofs.transported_square m _ (Nat.card H)
      (MarkedSupplierProjectors.cyclotomicCoefficient_square H χ (curvePeriodAction D)))
    Nat.card_pos
  have h2 := CyclotomicNumeratorRank.finrank_range_conj m a
  have h3 := PrimitiveCyclicProjector.finrank_range_baseChange ℚ a
  have h4 := PrimitiveCyclicProjector.finrank_range_rationalMap (curvePeriodAction D) H χ
  rw [h1, h2, ← h3]
  exact h4

#print axioms CyclotomicNumeratorRank.finrank_range_conj
#print axioms finrank_HQ_one_image_cyclotomicNumerator_aux

end GaloisCurveCover
end HodgeLean.Foundations.Program.G34Native
