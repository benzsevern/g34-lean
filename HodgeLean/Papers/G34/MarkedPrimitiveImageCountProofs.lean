module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.CyclotomicNumeratorRank
public import HodgeLean.Foundations.Library.Representation.RestrictionMultiplicity
public import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectorsDefs

/-! # Proofs for the retained primitive image count -/

noncomputable section

open CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Papers HodgeLean.Foundations
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem marked_hcount_aux (s : PrintedCoverIndex)
    (b : ↥MarkedSupplierProjectors.support) :
    Module.finrank ℚ (HQ (AbelianQuotient.imageSubvariety
        ((markedPrintedGeometricPrymFamily.cover s).cyclotomicNumerator
          (MarkedSupplierProjectors.expansion.subgroup b)
          (MarkedSupplierProjectors.expansion.character b))).B.X 1) =
      (orderOf (MarkedSupplierProjectors.expansion.character b)).totient *
        MarkedSupplierProjectors.rank s b := by
  rw [GaloisCurveCover.finrank_HQ_one_image_cyclotomicNumerator]
  congr 1
  exact rfd_finrank_eigen_eq_papersMult (MarkedSupplierProjectors.markedPeriodFDRep s) _ _

#print axioms marked_hcount_aux

end HodgeLean.Foundations.Program.G34Native
