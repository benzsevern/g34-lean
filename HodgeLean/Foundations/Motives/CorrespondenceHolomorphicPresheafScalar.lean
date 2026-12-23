module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamSheafificationIso

@[expose] public section

/-! # Scalar maps on the actual holomorphic presheaf complex
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Complex scalar multiplication before sheafification of the de Rham complex. -/
def holomorphicDeRhamPresheafComplexScalar (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (c : ℂ) :
    holomorphicDeRhamPresheafComplex X d ⟶ holomorphicDeRhamPresheafComplex X d :=
  CochainComplex.ofHom (fun p => scalarHolomorphicDeRhamPresheaf X d p c)
    (fun p => by
      rw [holomorphicDeRhamPresheafComplex_d]
      exact scalarHolomorphicDeRhamPresheaf_d X d p c)

end HodgeLean.Foundations.Motives
