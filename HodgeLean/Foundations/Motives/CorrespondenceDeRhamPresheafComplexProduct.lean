module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamComplexProductDifferential

@[expose] public section

/-! # Multiplication as a morphism of actual de Rham complexes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The actual holomorphic products assemble into a map from the total tensor complex. -/
def holomorphicDeRhamPresheafComplexProduct (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] :
    holomorphicDeRhamTensorPresheafComplex X d ⟶ holomorphicDeRhamPresheafComplex X d where
  f n := holomorphicDeRhamComplexProductComponent X d n
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst j
    rw [holomorphicDeRhamPresheafComplex_d]
    exact (holomorphicDeRhamComplexProductComponent_differential X d i).symm

end HodgeLean.Foundations.Motives
