module

public import HodgeLean.Foundations.ComplexSheafSingularDefs

@[expose] public section

/-! # Canonical normalization of the retained singular global regrading
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained singular global regrading is the actual canonical map-and-extension comparison. -/
theorem singularGlobalRegrade_eq_canonical (X : Over (Spec ↧ℂ)) (R : Type) [CommRing R] :
    HodgeLean.Foundations.globalSectionsSingularCochainComplexIntIsoExtendField R X =
      HomologicalComplex.mapExtendCanonicalIso
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor (TopCat.of (ComplexPoint X)))
        (AlgebraicTopology.Singular.singularCochainSheafComplex R (TopCat.of (ComplexPoint X)))
        ComplexShape.embeddingUpNat := by
  let Y := TopCat.of (ComplexPoint X)
  let F := TopCat.Sheaf.forget AddCommGrpCat Y
  let E := (evaluation (Opens Y)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y
  let S := AlgebraicTopology.Singular.singularCochainSheafComplex R Y
  let eComp : F ⋙ E ≅ G := Iso.refl _
  let comparison := (@Functor.mapHomologicalComplexCompIso ℕ
    _ _ _ _ _ _ _ _ _ _ _ _ eComp inferInstance
    (CategoryTheory.evaluation_preservesZeroMorphisms AddCommGrpCat
      (Opposite.op (⊤ : Opens Y))) inferInstance (ComplexShape.up ℕ)).app S
  have hh : comparison.inv = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext n
    rfl
  apply Iso.ext
  change (HomologicalComplex.mapExtendCanonicalIso G S ComplexShape.embeddingUpNat).hom ≫
    (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).map comparison.inv = _
  calc
    _ = (HomologicalComplex.mapExtendCanonicalIso G S ComplexShape.embeddingUpNat).hom ≫
        (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).map (𝟙 _) :=
      congrArg (fun f => (HomologicalComplex.mapExtendCanonicalIso G S
        ComplexShape.embeddingUpNat).hom ≫
          (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).map f) hh
    _ = _ :=
      (congrArg (fun f => (HomologicalComplex.mapExtendCanonicalIso G S
        ComplexShape.embeddingUpNat).hom ≫ f)
          ((ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).map_id
            ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj S))).trans
        (Category.comp_id _)

end HodgeLean.Foundations.Motives
