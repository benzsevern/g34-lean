module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafificationComplex
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamSheafComplexProduct

@[expose] public section

/-! # Normalization of actual de Rham sheafification
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Actual sheafification of the presheaf complex identifies with the original sheaf complex. -/
def holomorphicDeRhamSheafificationIso (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] :
    (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (holomorphicDeRhamPresheafComplex X d) ≅ holomorphicDeRhamComplex X d :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have hij' : i + 1 = j := hij
    subst j
    change (𝟙 _) ≫ (holomorphicDeRhamComplex X d).d i (i + 1) =
      (additiveSheafificationFunctor (TopCat.of (ComplexPoint X))).map
        ((holomorphicDeRhamPresheafComplex X d).d i (i + 1)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, holomorphicDeRhamComplex_d,
      holomorphicDeRhamPresheafComplex_d]
    rfl)

end HodgeLean.Foundations.Motives
