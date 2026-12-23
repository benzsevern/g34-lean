module

public import HodgeLean.Foundations.Motives.CorrespondenceFieldNormalization

@[expose] public section

/-! # Constant-complex normalization against single-degree complexes
-/

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Canonical inverse image on constant complexes preserves their literal single-degree normalizations. -/
theorem constantComplexInverseImageIso_single {A B : TopCat.{0}} (q : A ⟶ B)
    (V : AddCommGrpCat.{0}) :
    (constantComplexInverseImageIso q V).hom ≫
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
          ((TopCat.Sheaf.constantFunctor A).obj V) 0 0 rfl).hom =
      ((TopCat.Sheaf.pullback AddCommGrpCat q).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
            ((TopCat.Sheaf.constantFunctor B).obj V) 0 0 rfl).hom ≫
        ((TopCat.Sheaf.pullback AddCommGrpCat q).mapCochainComplexSingleFunctor 0).hom.app
          ((TopCat.Sheaf.constantFunctor B).obj V) ≫
        (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat A) 0).map
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso q V).hom := by
  simp only [constantComplexInverseImageIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeLean.Foundations.Motives
