module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicPresheafScalar

@[expose] public section

/-! # Scalar compatibility of the actual holomorphic sheafification
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Sheafification identifies the presheaf scalar map with the retained de Rham scalar map. -/
theorem holomorphicDeRhamSheafificationIso_scalar (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (c : ℂ) :
    (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (holomorphicDeRhamPresheafComplexScalar X d c) ≫
      (holomorphicDeRhamSheafificationIso X d).hom =
    (holomorphicDeRhamSheafificationIso X d).hom ≫
      scalarHolomorphicDeRhamComplex X d c := by
  apply HomologicalComplex.Hom.ext
  funext n
  let F := additiveSheafificationFunctor (TopCat.of (ComplexPoint X))
  change F.map (scalarHolomorphicDeRhamPresheaf X d n c) ≫ (𝟙 _) =
    (𝟙 _) ≫ F.map (scalarHolomorphicDeRhamPresheaf X d n c)
  rw [Category.comp_id, Category.id_comp]

end HodgeLean.Foundations.Motives
