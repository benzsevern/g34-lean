module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedProofs

/-! # Homogeneous equations on projective space over an affine Noetherian base -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Relative homogeneous equations for a closed subscheme of projective space over
an affine Noetherian chart.
Source: Stacks Project (2026), Tag 084M §31.32, and Tag 01M3 §27.8 (checked against source). -/
theorem projectiveFlattening_existsGradedPresentation (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ I, ProjectiveGradedPresents n I J :=
  ProjectiveFlatteningGradedProofs.projectiveFlattening_existsGradedPresentation_aux n J

#print axioms projectiveFlattening_existsGradedPresentation

end HodgeLean.Foundations.Library.Hilbert
