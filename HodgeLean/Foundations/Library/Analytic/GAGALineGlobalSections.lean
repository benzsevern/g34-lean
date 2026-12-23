module

public import HodgeLean.Foundations.LefschetzOneOne.GagaAnalytifyGlobalSections

/-! # The degree-zero comparison for the actual analytification of a line -/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne

namespace HodgeLean.Foundations.Library.Analytic

/-- Serre's degree-zero comparison for the actual normalization of analytification on a line.
The smooth and integral instances are the scope of the existing analytification functor.
Source: Serre, *Géométrie algébrique et géométrie analytique* (1956), §3, no. 12, Thm. 1
(checked against source). -/
def GAGALineGlobalSectionSurjectivity : Prop :=
  ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left), Function.Surjective (analytifyGlobalSection X L.module)

end HodgeLean.Foundations.Library.Analytic

#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineGlobalSectionSurjectivity
