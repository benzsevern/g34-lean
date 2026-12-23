module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedT1AmbientDefs

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedT1Ambient

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover referenceParameter)
open MarkedPrintedBaseComparison (fullBaseIndex fullBaseIndex_eq_slit fullBasePeriods)
open MarkedPrintedUnitSlit (point select)

open AlgebraicTopology.Singular CategoryTheory

set_option maxHeartbeats 400000 in
public theorem slitAmbientMark_eq_integrated_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    MarkedFullBasePrymTransport.slitAmbientMark hcover hmono walks b hb =
      actualSlitAmbientMark hcover hmono walks b hb := by
  let k := fullBaseIndex b
  let C := centreCover b
  let P := (b6m_period_comparison C.C).choose
  have hrefl (z : b6m_H1 C.C) : b6m_H1Equiv (Homeomorph.refl C.C) z = z := by
    change homologyMap ℤ 1 (𝟙 (TopCat.of C.C)) z = z
    rw [homologyMap_id, LinearMap.id_apply]
  have compare (k' : PrintedCoverIndex) (e : k = k') :
      (e ▸ (LinearEquiv.refl ℤ (b3_periodLattice ℂ C.C) :
        b3_periodLattice ℂ C.C ≃ₗ[ℤ] b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover k).C)) =
      retainedCoverPeriodMark (C := C) (D := markedPrintedGeometricPrymFamily.cover k')
        (e ▸ (Homeomorph.refl C.C : C.C ≃ₜ (markedPrintedGeometricPrymFamily.cover k).C)) := by
    cases e
    apply LinearEquiv.ext
    intro x
    change x = P (b6m_H1Equiv (Homeomorph.refl C.C) (P.symm x))
    rw [hrefl, P.apply_symm_apply]
  exact compare _ (fullBaseIndex_eq_slit b hb)

end HodgeLean.Foundations.Program.G34Native.MarkedT1Ambient
