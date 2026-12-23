module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.CyclotomicNumeratorRankProofs

/-!
# The rational `H¹` dimension of the cyclotomic numerator image on a Galois cover

For a Galois cover `D` with group `G`, a subgroup `H` and a character `χ : H →* ℂˣ` of order
`m`, the image of the cyclotomic numerator `D.cyclotomicNumerator H χ` in the Jacobian has
rational `H¹` of dimension `φ(m) · dim (ℂ ⊗ H₁)^{H, χ}`, the multiplicity being taken on the
complexified integral periods. Implication from three named inputs: the period formula of the
numerator (`cyclotomicNumerator_period`), the image dimension of a scaled projector
(`AbelianQuotient.finrank_HQ_one_imageSubvariety_of_scaled_projector`) and the rational
dimension of the primitive cyclic projector
(`PrimitiveCyclicProjector.finrank_range_rationalMap`). The multiplicity is on `H₁` and no
`H¹`-versus-`H₁` character comparison is used: the first input compares dimensions only.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native
namespace GaloisCurveCover

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The image of the cyclotomic numerator of `(H, χ)` has rational `H¹` of dimension `φ(orderOf χ)` times the dimension
of the `(H, χ)`-eigenspace on the complexified periods. Source: The G34 supplier application is in v1.5, §4.1 (all `V_t`
have the same dimension `h`) and Proposition 4.6, "Spaces, classes and degrees" (`dim P_i = φ(m_i) h_i / 2`), checked
against source; Serre, *Linear Representations of Finite Groups*, §2.6 (Theorem 8) and §12.1, citation not checked
against the text; `cyclotomicNumerator_period`, `finrank_HQ_one_imageSubvariety_of_scaled_projector`,
`PrimitiveCyclicProjector.finrank_range_baseChange` and `PrimitiveCyclicProjector.finrank_range_rationalMap`. -/
theorem finrank_HQ_one_image_cyclotomicNumerator {G : Type} [Group G] [Fintype G]
    {r : ℕ} (D : GaloisCurveCover G r) (H : Subgroup G) (χ : H →* ℂˣ) :
    Module.finrank ℚ
        (HQ (AbelianQuotient.imageSubvariety (D.cyclotomicNumerator H χ)).B.X 1) =
      (orderOf χ).totient *
        Module.finrank ℂ (rfd_eigen (MarkedSupplierProjectors.periodRep D) H χ) :=
  finrank_HQ_one_image_cyclotomicNumerator_aux D H χ

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example {G : Type} [Group G] [Fintype G]
    {r : ℕ} (D : GaloisCurveCover G r) (H : Subgroup G) (χ : H →* ℂˣ) :
    Module.finrank ℚ
        (HQ (AbelianQuotient.imageSubvariety (D.cyclotomicNumerator H χ)).B.X 1) =
      (orderOf χ).totient *
        Module.finrank ℂ (rfd_eigen (MarkedSupplierProjectors.periodRep D) H χ) :=
  finrank_HQ_one_image_cyclotomicNumerator D H χ

#print axioms finrank_HQ_one_image_cyclotomicNumerator

end GaloisCurveCover
end HodgeLean.Foundations.Program.G34Native
