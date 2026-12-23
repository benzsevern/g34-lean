module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ResolutionCoefficientTransport

@[expose] public section

/-! The fixed integral and rational sheaf cohomology identifications respect coefficients. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex
open HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The actual resolution coefficient map on the integer-indexed global complexes. -/
def globalResolutionCoefficientMap (X : TopCat.{0}) :=
  ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
    ).mapHomologicalComplex (.up ℤ)).map (rationalResolutionHom X).hom'

/-- The retained resolution cohomology equivalences identify the literal
coefficient map with the existing map of constant-sheaf cohomology. -/
theorem resolutionCohomologyEquiv_coefficients (X : TopCat.{0}) (n : ℕ)
    (v : (TopCat.Sheaf.globalSectionsComplexInt X
      (TopCat.Sheaf.ambientConstantInjectiveResolution X
        (AddCommGrpCat.of ℤ)).cochainComplex).homology (n : ℤ)) :
    HodgeLean.Topology.RationalSheafComparison.resolutionCohomologyEquiv X n
      (HomologicalComplex.homologyMap (globalResolutionCoefficientMap X) (n : ℤ) v) =
    Sheaf.H.map
      ((TopCat.Sheaf.constantFunctor X).map (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) n
      (resolutionCohomologyEquiv X n v) := by
  letI : HasDerivedCategory (TopCat.Sheaf AddCommGrpCat X) := HasDerivedCategory.standard _
  let R := TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)
  let S := TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)
  let F := 𝟭 (TopCat.Sheaf AddCommGrpCat X)
  let A : TopCat.Sheaf AddCommGrpCat X := (TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of (ULift ℤ))
  let a := (CochainComplex.singleFunctor _ 0).map (𝟙 A) ≫
    (F.mapCochainComplexSingleFunctor 0).inv.app A
  let c := (rationalResolutionHom X).hom'
  let T := functorHomTransport F
    (K := (CochainComplex.singleFunctor _ 0).obj A) (L := R.cochainComplex) a c
  have hc := integerHomComplexIso_id_transport X R.cochainComplex S.cochainComplex c
  have hn : (integerHomComplexIso X R.cochainComplex).inv ≫ T =
      globalResolutionCoefficientMap X ≫ (integerHomComplexIso X S.cochainComplex).inv := by
    rw [Iso.inv_comp_eq]
    dsimp only [globalResolutionCoefficientMap]
    rw [← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hp : HomologicalComplex.homologyMap
      (integerHomComplexIso X S.cochainComplex).inv (n : ℤ)
        (HomologicalComplex.homologyMap (globalResolutionCoefficientMap X) (n : ℤ) v) =
      HomologicalComplex.homologyMap T (n : ℤ)
        (HomologicalComplex.homologyMap
          (integerHomComplexIso X R.cochainComplex).inv (n : ℤ) v) := by
    have h := congrArg (fun k => HomologicalComplex.homologyMap k (n : ℤ)) hn
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact (ConcreteCategory.congr_hom h v).symm
  change S.extEquivCohomologyClass.symm
    (homologyAddEquiv _ _ (n : ℤ) (HomologicalComplex.homologyMap
      (integerHomComplexIso X S.cochainComplex).inv (n : ℤ)
        (HomologicalComplex.homologyMap (globalResolutionCoefficientMap X) (n : ℤ) v))) = _
  rw [hp]
  have ha : (F.mapHomologicalComplex (.up ℤ)).map R.ι' ≫ c =
      (F.mapCochainComplexSingleFunctor 0).hom.app _ ≫
        (CochainComplex.singleFunctor _ 0).map
          ((TopCat.Sheaf.constantFunctor X).map (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) ≫ S.ι' := by
    apply HomologicalComplex.Hom.ext
    funext j
    by_cases hj : j = 0
    · subst j
      have hz := congrArg (fun k => k.f 0) (rationalResolutionHom X).ι'_comp_hom'
      simp only [R, S, c, F, HomologicalComplex.comp_f,
        Functor.mapHomologicalComplex_map_f, Functor.id_map, Functor.id_obj,
        Functor.mapCochainComplexSingleFunctor,
        HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        Iso.inv_hom_id, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
        Category.assoc, Category.id_comp] at hz ⊢
      convert hz using 1 <;> rfl

    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
        ((TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of ℤ)) j hj).eq_of_src _ _

  have ht := resolutionHomology_transport F R S (𝟙 A)
    ((TopCat.Sheaf.constantFunctor X).map (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) c ha n
    (HomologicalComplex.homologyMap (integerHomComplexIso X R.cochainComplex).inv (n : ℤ) v)
  simp only [F, Abelian.Ext.id_mapExactFunctor, Abelian.Ext.mk₀_id_comp] at ht
  convert ht using 1 <;> rfl

#print axioms resolutionCohomologyEquiv_coefficients
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
