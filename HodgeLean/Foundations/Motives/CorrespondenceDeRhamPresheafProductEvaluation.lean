module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafProductDegree

@[expose] public section

/-! # Evaluation of the actual presheaf tensor product map
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
attribute [local instance] chartFieldModule chartFieldTower

/-- On a pure tensor the indexed presheaf product is the original holomorphic product. -/
theorem holomorphicDeRhamPresheafProductOf_tmul (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ)
    {p q k : ℕ} (h : p + q = k) (a : HolomorphicForm X d U p)
    (b : HolomorphicForm X d U q) :
    (holomorphicDeRhamPresheafProductOf X d h).app U (a ⊗ₜ[ℤ] b) =
      holomorphicFormProductOf X d U h a b := rfl

end HodgeLean.Foundations.Motives
