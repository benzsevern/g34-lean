module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantHodgePullback
public import HodgeLean.Foundations.Motives.CorrespondenceExtendMapComponents

@[expose] public section

/-! # Normalization of inverse image on constant complexes
-/

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The canonical inverse-image isomorphism on the actual extended constant complexes. -/
def constantComplexInverseImageIso {A B : TopCat.{0}} (q : A ⟶ B) (V : AddCommGrpCat.{0}) :
    ((TopCat.Sheaf.pullback AddCommGrpCat q).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat B)).obj
        ((TopCat.Sheaf.constantFunctor B).obj V)).extend ComplexShape.embeddingUpNat) ≅
      ((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat A)).obj
        ((TopCat.Sheaf.constantFunctor A).obj V)).extend ComplexShape.embeddingUpNat := by
  let F := TopCat.Sheaf.pullback AddCommGrpCat q
  exact (F.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        ((TopCat.Sheaf.constantFunctor B).obj V) 0 0 rfl) ≪≫
    (F.mapCochainComplexSingleFunctor 0).app ((TopCat.Sheaf.constantFunctor B).obj V) ≪≫
    (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat A) 0).mapIso
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso q V) ≪≫
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
      ((TopCat.Sheaf.constantFunctor A).obj V) 0 0 rfl).symm

/-- The nonnegative constant complex pullback is ordinary sheaf restriction in degree zero. -/
theorem constantSheafComplexPullbackNat_zero {A B : TopCat.{0}} (q : A ⟶ B)
    (V : AddCommGrpCat.{0}) :
    (constantSheafComplexPullbackNat q V).f (0 : ℕ) = TopCat.Sheaf.constantRestriction q V := by
  rfl

/-- The integer-indexed constant pullback retains actual sheaf restriction through the extension comparisons. -/
theorem constantSheafComplexPullbackInt_zero_normalized {A B : TopCat.{0}} (q : A ⟶ B)
    (V : AddCommGrpCat.{0}) :
    (((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat B)).obj
      ((TopCat.Sheaf.constantFunctor B).obj V)).extendXIso ComplexShape.embeddingUpNat
        (i := 0) (i' := 0) rfl).inv ≫
      (constantSheafComplexPullbackInt q V).f (0 : ℤ) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat q).map
          (((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat A)).obj
            ((TopCat.Sheaf.constantFunctor A).obj V)).extendXIso ComplexShape.embeddingUpNat
              (i := 0) (i' := 0) rfl).hom =
      TopCat.Sheaf.constantRestriction q V := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat q
  letI : P.Additive := Functor.additive_of_preserves_binary_products _
  exact (extendMappedComplexHom_component P ComplexShape.embeddingUpNat
    (constantSheafComplexPullbackNat q V) (i := 0) (j := 0) rfl).trans
      (constantSheafComplexPullbackNat_zero q V)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- In degree zero, the canonical complex inverse-image isomorphism is the canonical sheaf isomorphism. -/
theorem constantComplexInverseImageIso_zero_normalized {A B : TopCat.{0}} (q : A ⟶ B)
    (V : AddCommGrpCat.{0}) :
    (TopCat.Sheaf.pullback AddCommGrpCat q).map
        (((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat B)).obj
          ((TopCat.Sheaf.constantFunctor B).obj V)).extendXIso ComplexShape.embeddingUpNat
            (i := 0) (i' := 0) rfl).inv ≫
      (constantComplexInverseImageIso q V).hom.f (0 : ℤ) ≫
        (((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat A)).obj
          ((TopCat.Sheaf.constantFunctor A).obj V)).extendXIso ComplexShape.embeddingUpNat
            (i := 0) (i' := 0) rfl).hom =
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso q V).hom := by
  simp only [constantComplexInverseImageIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.extendSingleIso_hom_f, HomologicalComplex.extendSingleIso_inv_f,
    Functor.mapCochainComplexSingleFunctor,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    CochainComplex.singleFunctor, CochainComplex.singleFunctors,
    HomologicalComplex.single_map_f_self, Functor.map_comp, Category.assoc,
    CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, Functor.map_id,
    Category.id_comp, Category.comp_id, Iso.inv_hom_id_map_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  change (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso q V).hom ≫
    𝟙 ((TopCat.Sheaf.constantFunctor A).obj V) = _
  exact Category.comp_id _

end HodgeLean.Foundations.Motives
