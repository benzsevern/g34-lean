module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafProduct
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicProductDegree

@[expose] public section

/-! # Indexed multiplication on holomorphic de Rham presheaves
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
attribute [local instance] chartFieldModule chartFieldTower

/-- The actual tensor product morphism with its output degree supplied explicitly. -/
def holomorphicDeRhamPresheafProductOf (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] {p q k : ℕ} (h : p + q = k) :
    additiveTensorPresheaf (holomorphicDeRhamPresheaf X d p)
      (holomorphicDeRhamPresheaf X d q) ⟶ holomorphicDeRhamPresheaf X d k :=
  additiveTensorPresheafLift _ _ _
    (fun U => (holomorphicFormProductOf X d U h).restrictScalars₁₂ ℤ ℤ)
    (by
      intro U V i a b
      subst k
      exact holomorphicFormProduct_restriction X d i p q a b)

end HodgeLean.Foundations.Motives
