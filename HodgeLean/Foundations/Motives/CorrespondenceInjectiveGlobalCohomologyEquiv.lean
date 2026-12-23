module

public import HodgeLean.Foundations.ComplexSheafSingularParts.EdgeMap

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The actual edge map is an integer-linear equivalence for a K-injective complex. -/
def injectiveGlobalCohomologyHypercohomologyEquiv (X : Over (Spec ↧ℂ))
    (I : CochainComplex (AnalyticAdditiveSheaf X) ℤ) [I.IsKInjective] (n : ℤ) :
    (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) I).homology n ≃ₗ[ℤ]
      ℍ^n(X; I) :=
  (AddEquiv.ofBijective (globalSectionsToHypercohomology X I n)
    (globalSectionsToHypercohomology_bijective_of_isKInjective X I n)).toIntLinearEquiv

end HodgeLean.Foundations.Motives
