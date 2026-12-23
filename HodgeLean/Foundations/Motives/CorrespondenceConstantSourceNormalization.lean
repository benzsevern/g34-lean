module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantSingleNormalization

@[expose] public section

/-! # Source transport for the literal single-degree constant complex
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The single-degree source normalization intertwines the two inverse maps on actual constant complexes. -/
theorem constantComplexInverseImageIso_single_source {A B : TopCat.{0}} (q : A ⟶ B)
    (V : AddCommGrpCat.{0}) :
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        ((TopCat.Sheaf.constantFunctor A).obj V) 0 0 rfl).hom ≫
      (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat A) 0).map
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso q V).inv ≫
      ((TopCat.Sheaf.pullback AddCommGrpCat q).mapCochainComplexSingleFunctor 0).inv.app
        ((TopCat.Sheaf.constantFunctor B).obj V) =
    (constantComplexInverseImageIso q V).inv ≫
      ((TopCat.Sheaf.pullback AddCommGrpCat q).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
          ((TopCat.Sheaf.constantFunctor B).obj V) 0 0 rfl).hom := by
  let S := CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat A) 0
  let F := TopCat.Sheaf.pullback AddCommGrpCat q
  have h := congrArg (fun k => k ≫
    S.map (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso q V).inv ≫
    (F.mapCochainComplexSingleFunctor 0).inv.app ((TopCat.Sheaf.constantFunctor B).obj V))
    (constantComplexInverseImageIso_single q V)
  dsimp only [S, F] at h
  simp only [Category.assoc, Iso.hom_inv_id_map_assoc, Iso.hom_inv_id_app_assoc,
    Iso.hom_inv_id_app, Category.comp_id] at h
  have h' := h.trans (Category.comp_id _)
  apply (cancel_epi (constantComplexInverseImageIso q V).hom).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h'

end HodgeLean.Foundations.Motives
