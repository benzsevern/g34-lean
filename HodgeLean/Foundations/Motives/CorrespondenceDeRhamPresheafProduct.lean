module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorLift
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicProductRestriction

@[expose] public section

/-! # Multiplication on the holomorphic de Rham presheaves
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
attribute [local instance] chartFieldModule chartFieldTower

/-- The actual holomorphic product gives a map from the integer tensor presheaf. -/
def holomorphicDeRhamPresheafProduct (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    additiveTensorPresheaf (holomorphicDeRhamPresheaf X d p)
      (holomorphicDeRhamPresheaf X d q) ⟶ holomorphicDeRhamPresheaf X d (p + q) :=
  additiveTensorPresheafLift _ _ _
    (fun U => (holomorphicFormProduct X d U p q).restrictScalars₁₂ ℤ ℤ)
    (fun i a b => holomorphicFormProduct_restriction X d i p q a b)

end HodgeLean.Foundations.Motives
