module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantSingleNormalization

@[expose] public section

/-! # Coefficients in the single-degree normalization of inverse image
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The constant-complex normalization intertwines any change of coefficient group. -/
theorem constantComplexInverseImageIso_single_coefficients {A B : TopCat.{0}} (q : A ⟶ B)
    {V W : AddCommGrpCat.{0}} (u : V ⟶ W) :
    (constantComplexInverseImageIso q V).hom ≫
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
          ((TopCat.Sheaf.constantFunctor A).obj V) 0 0 rfl).hom ≫
        (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat A) 0).map
          ((TopCat.Sheaf.constantFunctor A).map u) =
      ((TopCat.Sheaf.pullback AddCommGrpCat q).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
          ((TopCat.Sheaf.constantFunctor B).obj V) 0 0 rfl).hom ≫
          (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat B) 0).map
            ((TopCat.Sheaf.constantFunctor B).map u)) ≫
        ((TopCat.Sheaf.pullback AddCommGrpCat q).mapCochainComplexSingleFunctor 0).hom.app
          ((TopCat.Sheaf.constantFunctor B).obj W) ≫
        (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat A) 0).map
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso q W).hom := by
  let F := TopCat.Sheaf.pullback AddCommGrpCat q
  let S := CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat A) 0
  have hc := congrArg S.map (pullbackConstantsIso_hom_naturality q u)
  simp only [Functor.map_comp] at hc
  have hn := (F.mapCochainComplexSingleFunctor 0).hom.naturality
    ((TopCat.Sheaf.constantFunctor B).map u)
  simp only [Functor.comp_map] at hn
  rw [← Category.assoc, constantComplexInverseImageIso_single]
  simp only [Functor.map_comp, Category.assoc]
  rw [← hc]
  simpa only [Category.assoc] using congrArg
    (fun k => (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        ((TopCat.Sheaf.constantFunctor B).obj V) 0 0 rfl).hom ≫ k ≫
      S.map (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso q W).hom) hn.symm

end HodgeLean.Foundations.Motives
