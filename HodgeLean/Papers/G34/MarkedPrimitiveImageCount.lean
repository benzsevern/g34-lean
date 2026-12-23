module
-- shake: keep-all

public import HodgeLean.Papers.G34.MarkedPrimitiveImageCountProofs

/-! # The primitive image count `hcount` on the marked fibre

At every marked printed cover `s` and every retained Brauer term `b`, the image of the cyclotomic
numerator of `(expansion.subgroup b, expansion.character b)` has rational `H¹` of dimension
`φ(orderOf (expansion.character b)) · rank s b`. This is the `hcount` binder of the coordinate
example at `Papers/G34/OrderedSupplierRankChecks.lean` (its `embeddedImage s b` is this image and
its `(chart b).m` is this order, both definitionally). Implication from
`GaloisCurveCover.finrank_HQ_one_image_cyclotomicNumerator` and
`rfd_finrank_eigen_eq_papersMult`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Papers HodgeLean.Foundations
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- `hcount` on the marked fibre: the image of the cyclotomic numerator of the retained Brauer term `b`
on the marked cover `s` has rational `H¹` of dimension `φ(m_b) · rank s b`, with
`m_b = orderOf (expansion.character b)` and `rank s b` the multiplicity of the character on the
complexified periods.
Source: G34 v1.5, §4.1 (all `V_t` have the same dimension `h`) and Proposition 4.6, "Spaces,
classes and degrees" (`dim_ℚ H¹(P_i) = φ(m_i) h_i`), checked against source;
`GaloisCurveCover.finrank_HQ_one_image_cyclotomicNumerator` and
`rfd_finrank_eigen_eq_papersMult`. -/
theorem marked_hcount (s : PrintedCoverIndex)
    (b : ↥MarkedSupplierProjectors.support) :
    Module.finrank ℚ (HQ (AbelianQuotient.imageSubvariety
        ((markedPrintedGeometricPrymFamily.cover s).cyclotomicNumerator
          (MarkedSupplierProjectors.expansion.subgroup b)
          (MarkedSupplierProjectors.expansion.character b))).B.X 1) =
      (orderOf (MarkedSupplierProjectors.expansion.character b)).totient *
        MarkedSupplierProjectors.rank s b :=
  marked_hcount_aux s b

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example (s : PrintedCoverIndex)
    (b : ↥MarkedSupplierProjectors.support) :
    Module.finrank ℚ (HQ (AbelianQuotient.imageSubvariety
        ((markedPrintedGeometricPrymFamily.cover s).cyclotomicNumerator
          (MarkedSupplierProjectors.expansion.subgroup b)
          (MarkedSupplierProjectors.expansion.character b))).B.X 1) =
      (orderOf (MarkedSupplierProjectors.expansion.character b)).totient *
        MarkedSupplierProjectors.rank s b :=
  marked_hcount s b

#print axioms marked_hcount

end HodgeLean.Foundations.Program.G34Native
