module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendMapFunctorNormalization
public import HodgeLean.Foundations.ComplexSheafSingular

@[expose] public section

/-! # The literal extension normalization of global singular cochains
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original global singular extension isomorphism has the canonical mapping-and-extension morphism. -/
theorem globalSectionsSingularExtension_hom (K : Type) [CommRing K] (X : Over (Spec ↧ℂ)) :
    (globalSectionsSingularCochainComplexIntIsoExtendField K X).hom =
      (HomologicalComplex.mapExtendCanonicalIso
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor (TopCat.of (ComplexPoint X)))
        (AlgebraicTopology.Singular.singularCochainSheafComplex K (TopCat.of (ComplexPoint X)))
        ComplexShape.embeddingUpNat).hom := by
  change (HomologicalComplex.mapExtendCanonicalIso
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor (TopCat.of (ComplexPoint X)))
      (AlgebraicTopology.Singular.singularCochainSheafComplex K (TopCat.of (ComplexPoint X)))
      ComplexShape.embeddingUpNat).hom ≫
    HomologicalComplex.extendMap (𝟙 _) ComplexShape.embeddingUpNat = _
  rw [HomologicalComplex.extendMap_id, Category.comp_id]

end HodgeLean.Foundations.Motives
