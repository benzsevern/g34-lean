module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantInverseImage

@[expose] public section

/-! # Agreement of canonical constant-complex inverse images
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The adjunct of actual constant restriction is the canonical complex inverse-image isomorphism. -/
theorem constantComplexInverseImageIso_hom_adjunct {A B : TopCat.{0}} (q : A ⟶ B)
    (V : AddCommGrpCat.{0}) :
    sheafComplexPullbackAdjunct q (constantSheafComplexPullbackInt q V) =
      (constantComplexInverseImageIso q V).hom := by
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : j = 0
  · subst j
    let F := TopCat.Sheaf.pullback AddCommGrpCat q
    let S := (CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat B)).obj
      ((TopCat.Sheaf.constantFunctor B).obj V)
    let T := (CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat A)).obj
      ((TopCat.Sheaf.constantFunctor A).obj V)
    let es := S.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
    let et := T.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
    apply (cancel_epi ((F.mapIso es).inv)).mp
    apply (cancel_mono et.hom).mp
    simp only [Functor.mapIso_inv, Category.assoc]
    rw [constantComplexInverseImageIso_zero_normalized q V]
    change F.map es.inv ≫
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _).symm
          ((constantSheafComplexPullbackInt q V).f (0 : ℤ)) ≫ et.hom =
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso q V).hom
    apply ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply]
    exact (constantSheafComplexPullbackInt_zero_normalized q V).trans
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso_hom_adjunct q V).symm
  · let E := HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
      ((TopCat.Sheaf.constantFunctor A).obj V) 0 0 rfl
    have hz := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (0 : ℤ)
      ((TopCat.Sheaf.constantFunctor A).obj V) j hj).of_iso
        ((HomologicalComplex.eval _ _ j).mapIso E)
    exact hz.eq_of_tgt _ _

end HodgeLean.Foundations.Motives
