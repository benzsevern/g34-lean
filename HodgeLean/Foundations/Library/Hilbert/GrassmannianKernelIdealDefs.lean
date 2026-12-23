module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.Families (Product)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The ideal of the evaluated tautological kernel over the whole degree Grassmannian.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §5, proof of Theorem 5.2, property (F). -/
abbrev grassmannianKernelIdeal (n d k : ℕ) :
    (Product (degreeProjectiveSpace n) (projectiveDegreeGrassmannian n d k)).IdealSheafData :=
  grassmannianLocusDegreeIdeal (𝟙 (projectiveDegreeGrassmannian n d k))

example (n d k : ℕ) :
    (grassmannianKernelIdeal n d k).subscheme ⟶
      Product (degreeProjectiveSpace n) (projectiveDegreeGrassmannian n d k) :=
  (grassmannianKernelIdeal n d k).subschemeι

#print axioms grassmannianKernelIdeal

end HodgeLean.Foundations.Library.Hilbert
