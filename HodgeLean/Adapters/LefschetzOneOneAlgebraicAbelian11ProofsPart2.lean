module

public import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian11ProofsPart1

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Foundations Set Topology
open TopCat.Sheaf

set_option quotPrecheck false in
local notation "TopCat.Sheaf.supportH" => TopCat.Sheaf.supportH.{0, 0}

namespace HodgeLean.Adapters

set_option maxHeartbeats 400000

open TopCat.Sheaf in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem bh11b_supportedInjective_forget
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (U V : Opens (ComplexPoint X)) (n : ℤ) :
    (complexSupportedSingularInjectiveHomologyIso X U V n).hom ≫
      HomologicalComplex.homologyMap
        (supportRestrictionSectionsComplexShortComplex
          (TopCat.of (ComplexPoint X)) U V (ambientRationalInjectiveComplex X)).f n =
    HomologicalComplex.homologyMap
        (supportRestrictionSectionsComplexShortComplex
          (TopCat.of (ComplexPoint X)) U V
          (rationalSingularCochainComplex (TopCat.of (ComplexPoint X)))).f n ≫
      HomologicalComplex.homologyMap
        (((supportEvaluation (TopCat.of (ComplexPoint X)) V).mapHomologicalComplex ℤᵘᵖ).map
          (complexSingularToAmbientInjective X)) n := by
  change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
    HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  change ((supportEvaluation (TopCat.of (ComplexPoint X)) V).mapHomologicalComplex ℤᵘᵖ).map _ ≫
    ((supportEvaluation (TopCat.of (ComplexPoint X)) V).mapHomologicalComplex ℤᵘᵖ).map _ =
    ((supportEvaluation (TopCat.of (ComplexPoint X)) V).mapHomologicalComplex ℤᵘᵖ).map _ ≫
    ((supportEvaluation (TopCat.of (ComplexPoint X)) V).mapHomologicalComplex ℤᵘᵖ).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact ((sheafSectionsSupportedOutsideInclusion (TopCat.of (ComplexPoint X)) U).mapHomologicalComplex
    ℤᵘᵖ).naturality (complexSingularToAmbientInjective X)



open CategoryTheory.Limits Opposite in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem bh11b_terminal_evaluation
    (Y : TopCat.{0}) (F : TopCat.Sheaf AddCommGrpCat Y)
    (g : (CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology Y)).obj ⊤ ⟶ F) :
    TopCat.Sheaf.integerConstantHomAddEquivGlobalSections F
      ((TopCat.Sheaf.constantFunctor Y).map
        (AddCommGrpCat.ofHom (AddEquiv.ulift.symm : ℤ ≃+ ULift ℤ).toAddMonoidHom) ≫
        (CategoryTheory.Sheaf.freeAbelianSheafTerminalIso isTerminalTop).inv ≫ g) =
      CategoryTheory.Sheaf.freeAbelianSheafHomAddEquiv ⊤ F g := by
  let t := CategoryTheory.Sheaf.freeAbelianSheafTerminalIso
    (J := Opens.grothendieckTopology Y) isTerminalTop
  let l := (TopCat.Sheaf.constantFunctor Y).map
    (AddCommGrpCat.ofHom (AddEquiv.ulift.symm : ℤ ≃+ ULift ℤ).toAddMonoidHom)
  let e := ((TopCat.Sheaf.forget AddCommGrpCat Y).mapIso t).app (op ⊤)
  have hgen : e.hom (CategoryTheory.Sheaf.freeAbelianSheafGenerator (J := Opens.grothendieckTopology Y) ⊤) =
      l.hom.app (op ⊤)
        ((toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of ℤ))).app (op ⊤) (1 : ℤ)) := by
    dsimp only [e, l, t, CategoryTheory.Sheaf.freeAbelianSheafTerminalIso,
      CategoryTheory.Sheaf.freeAbelianSheafGenerator]
    have hn (P Q : (Opens Y)ᵒᵖ ⥤ AddCommGrpCat) (η : P ⟶ Q) (x : P.obj (op ⊤)) :
        (sheafifyMap (Opens.grothendieckTopology Y) η).app (op ⊤)
          ((toSheafify (Opens.grothendieckTopology Y) P).app (op ⊤) x) =
        (toSheafify (Opens.grothendieckTopology Y) Q).app (op ⊤) (η.app (op ⊤) x) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (toSheafify_naturality (Opens.grothendieckTopology Y) η) (op ⊤)) x).symm
    erw [hn, hn]
    congr 1
  change g.hom.app (op ⊤) (e.inv (l.hom.app (op ⊤)
    ((toSheafify (Opens.grothendieckTopology Y)
      ((Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of ℤ))).app (op ⊤) (1 : ℤ)))) =
    g.hom.app (op ⊤) (CategoryTheory.Sheaf.freeAbelianSheafGenerator ⊤)
  erw [← hgen, Iso.hom_inv_id_apply]

open TopCat.Sheaf CategoryTheory.Limits Opposite in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem bh11b_homComplex_supported_forget
    (Y : TopCat.{0}) (U : Opens Y)
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat Y) ℤ) :
    CochainComplex.HomComplex.precompMap
      ((CochainComplex.singleFunctor _ 0).map
        ((TopCat.Sheaf.constantFunctor Y).map
          (AddCommGrpCat.ofHom (AddEquiv.ulift.symm : ℤ ≃+ ULift ℤ).toAddMonoidHom) ≫
          (CategoryTheory.Sheaf.freeAbelianSheafTerminalIso isTerminalTop).inv ≫
          cokernel.π ((CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology Y)).map
            (homOfLE (le_top : U ≤ ⊤))))) K ≫
      (homComplexSingleIntegerIsoGlobalSections Y K).hom =
    (homComplexPairSheafIsoSupportedSections Y U ⊤ U (top_inf_eq U) K).hom ≫
      (supportRestrictionSectionsComplexShortComplex Y U ⊤ K).f := by
  dsimp only [homComplexSingleIntegerIsoGlobalSections,
    homComplexPairSheafIsoSupportedSections, Iso.trans_hom]
  rw [← Category.assoc,
    CochainComplex.HomComplex.precompMap_single_fromSingleZeroIsoPreadditiveCoyoneda,
    Category.assoc, Category.assoc]
  congr 1
  apply HomologicalComplex.hom_ext
  intro i
  change _ ≫ (integerConstantHomIsoGlobalSectionsFunctor Y).hom.app (K.X i) =
    (pairSheafHomIsoSupportedSections Y U ⊤ U (top_inf_eq U) (K.X i)).hom ≫
      ((sheafSectionsSupportedOutsideInclusion Y U).app (K.X i)).hom.app (op ⊤)
  rw [pairSheafHomIsoSupportedSections_hom_inclusion]
  apply AddCommGrpCat.hom_ext
  ext g
  exact bh11b_terminal_evaluation Y (K.X i)
    (cokernel.π ((CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology Y)).map
      (homOfLE (le_top : U ≤ ⊤))) ≫ g)



section ExtBridge
set_option linter.auxLemma false
open TopCat.Sheaf CategoryTheory.Abelian CategoryTheory.Limits Opposite
variable (Y : TopCat.{0})
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat)]
local instance bh11b_derived_sheaf : HasDerivedCategory (TopCat.Sheaf AddCommGrpCat Y) :=
  HasDerivedCategory.standard _
local instance bh11b_derived_opens : HasDerivedCategory (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat) :=
  HasDerivedCategory.standard _
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 400000 in
private theorem bh11b_relH_injective_forget (U : Opens Y)
    (F : TopCat.Sheaf AddCommGrpCat Y)
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat Y) ℤ) [I.IsKInjective]
    (ι : (CochainComplex.singleFunctor _ 0).obj F ⟶ I) [QuasiIso ι]
    (n : ℕ) (x : CategoryTheory.Sheaf.relH F n (homOfLE (le_top : U ≤ ⊤))) :
    let k := (TopCat.Sheaf.constantFunctor Y).map
        (AddCommGrpCat.ofHom (AddEquiv.ulift.symm : ℤ ≃+ ULift ℤ).toAddMonoidHom) ≫
        (CategoryTheory.Sheaf.freeAbelianSheafTerminalIso isTerminalTop).inv ≫
        cokernel.π ((CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology Y)).map
          (homOfLE (le_top : U ≤ ⊤)))
    CochainComplex.HomComplex.homologyAddEquiv (integerConstantSingleComplex Y) I n
      (HomologicalComplex.homologyMap (homComplexSingleIntegerIsoGlobalSections Y I).inv n
        (HomologicalComplex.homologyMap
          (supportRestrictionSectionsComplexShortComplex Y U ⊤ I).f n
          (relHAddEquivSupportedSectionsHomology Y U ⊤ U (top_inf_eq U) F I ι n x))) =
    CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass (integerConstantSingleComplex Y) I n
      (DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map k) ≫
        x.hom ≫ (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map ι)) := by
  dsimp only
  let P := pairSheaf' Y U ⊤ U (top_inf_eq U)
  let k := (TopCat.Sheaf.constantFunctor Y).map
      (AddCommGrpCat.ofHom (AddEquiv.ulift.symm : ℤ ≃+ ULift ℤ).toAddMonoidHom) ≫
      (CategoryTheory.Sheaf.freeAbelianSheafTerminalIso isTerminalTop).inv ≫
      cokernel.π ((CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology Y)).map
        (homOfLE (le_top : U ≤ ⊤)))
  let p := CochainComplex.HomComplex.precompMap ((CochainComplex.singleFunctor _ 0).map k) I
  have hchain : (homComplexPairSheafIsoSupportedSections Y U ⊤ U (top_inf_eq U) I).hom ≫
      (supportRestrictionSectionsComplexShortComplex Y U ⊤ I).f ≫
      (homComplexSingleIntegerIsoGlobalSections Y I).inv = p := by
    rw [← Category.assoc, ← bh11b_homComplex_supported_forget, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hh := congrArg (fun f => HomologicalComplex.homologyMap f (n : ℤ)) hchain
  simp only [HomologicalComplex.homologyMap_comp] at hh
  dsimp only [relHAddEquivSupportedSectionsHomology, AddEquiv.trans_apply,
    isoHomCongrAddEquiv_apply, Iso.refl_inv, Category.id_comp, Functor.mapIso_hom, asIso_hom,
    Ext.homAddEquiv_apply]
  rw [Iso.addCommGroupIsoToAddEquiv_apply, HomologicalComplex.homologyMapIso_hom]
  have hhe := fun a => ConcreteCategory.congr_hom hh a
  simp only [ConcreteCategory.comp_apply] at hhe
  erw [hhe]
  erw [CochainComplex.HomComplex.homologyAddEquiv_precompMap, AddEquiv.apply_symm_apply]
  erw [isoHomCongrAddEquiv_apply, Iso.refl_inv, Category.id_comp]
  exact (CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass_precomp
    ((CochainComplex.singleFunctor _ 0).map k) I n
    (x.hom ≫ (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map ι))).symm
end ExtBridge



set_option maxHeartbeats 400000 in
private theorem bh11b_kInjective_localization
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (A I : CochainComplex C ℤ) [I.IsKInjective]
    [Localization.HasSmallLocalizedShiftedHom
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) ℤ A I] (n : ℤ)
    (x : ShiftedHom (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj I) n) :
    Localization.SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      DerivedCategory.Q
      ((CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass A I n x).toSmallShiftedHom) = x := by
  obtain ⟨c, rfl⟩ := (CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass A I n).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  obtain ⟨z, rfl⟩ := c.mk_surjective
  rw [CochainComplex.HomComplex.CohomologyClass.equiv_toSmallShiftedHom_mk,
    CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass_symm_mk]



section EdgeComparison
open HodgeLean.Foundations TopCat.Sheaf CategoryTheory.Limits
set_option linter.auxLemma false
variable (X : Over (Spec ↧ℂ))
local instance bh11b_edge_derived : HasDerivedCategory (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _
local instance bh11b_edge_derived_opens : HasDerivedCategory (CategoryTheory.Sheaf
  (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat) := bh11b_edge_derived X
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem bh11b_edge_kInjective
    (I : CochainComplex (AnalyticAdditiveSheaf X) ℤ) [I.IsKInjective] (n : ℤ)
    (x : DerivedCategory.Q.obj (integerConstantSingleComplex (TopCat.of (ComplexPoint X))) ⟶
      (DerivedCategory.Q.obj I)⟦n⟧) :
    Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
      (cohomologyClassToHypercohomology X I n
        (CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass
          (integerConstantSingleComplex (TopCat.of (ComplexPoint X))) I n x)) =
      DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingle X).hom ≫ x := by
  change Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
    ((Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
      (constantIntegerSheafComplexIntIsoSingle X).hom).comp
      (CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass
        (integerConstantSingleComplex (TopCat.of (ComplexPoint X))) I n x).toSmallShiftedHom
      (add_zero n)) = _
  rw [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_mk₀]
  rw [bh11b_kInjective_localization]
  simp only [ShiftedHom.mk₀_comp]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem bh11b_forgetSupport_hom (S : Closeds (ComplexPoint X)) (n : ℕ)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ)) n) :
    (ComplexPoint.forgetSupport ℚ X S n u).hom =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map
        ((CategoryTheory.Sheaf.freeAbelianSheafTerminalIso isTerminalTop).inv ≫
          cokernel.π ((CategoryTheory.Sheaf.freeAbelianSheaf
            (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))).map
            (homOfLE (le_top : S.compl ≤ ⊤))))) ≫ u.hom := by
  change ((CategoryTheory.Abelian.Ext.mk₀.{0}
    (CategoryTheory.Sheaf.freeAbelianSheafTerminalIso isTerminalTop).inv).comp
      ((CategoryTheory.Abelian.Ext.mk₀.{0}
        (cokernel.π ((CategoryTheory.Sheaf.freeAbelianSheaf
          (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))).map
          (homOfLE (le_top : S.compl ≤ ⊤))))).comp u (zero_add n)) (zero_add n)).hom = _
  rw [CategoryTheory.Abelian.Ext.comp_hom, CategoryTheory.Abelian.Ext.comp_hom,
    CategoryTheory.Abelian.Ext.mk₀_hom, CategoryTheory.Abelian.Ext.mk₀_hom]
  simp only [ShiftedHom.mk₀_comp, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  rfl
variable [HasExt.{0} (CategoryTheory.Sheaf
  (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat)]
local instance (A B : CochainComplex (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat) ℤ) :
    Localization.HasSmallLocalizedShiftedHom.{1}
      (HomologicalComplex.quasiIso _ ℤᵘᵖ) ℤ A B := by
  intro a b
  exact Localization.hasSmallLocalizedHom_of_isLocalization _ DerivedCategory.Q
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 100000 in
private theorem bh11b_support_injective_localization (S : Closeds (ComplexPoint X)) (n : ℕ)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ)) n) :
    let Y := TopCat.of (ComplexPoint X)
    let k := (TopCat.Sheaf.constantFunctor Y).map
        (AddCommGrpCat.ofHom (AddEquiv.ulift.symm : ℤ ≃+ ULift ℤ).toAddMonoidHom) ≫
        (CategoryTheory.Sheaf.freeAbelianSheafTerminalIso isTerminalTop).inv ≫
        cokernel.π ((CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology Y)).map
          (homOfLE (le_top : S.compl ≤ ⊤)))
    Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
      (globalSectionsToHypercohomology X (ambientRationalInjectiveComplex X) (n : ℤ)
        (HomologicalComplex.homologyMap
          (supportRestrictionSectionsComplexShortComplex Y S.compl ⊤
            (ambientRationalInjectiveComplex X)).f (n : ℤ)
          (rationalSupportAddEquivSupportedInjectiveHomology X S n u))) =
      DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingle X).hom ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).map k) ≫
          u.hom ≫ (shiftFunctor _ (n : ℤ)).map
            (DerivedCategory.Q.map (ambientRationalInjectiveSingleAugmentation X)) := by
  let : (ambientRationalInjectiveComplex X).IsKInjective :=
    ambientRationalInjectiveComplex_isKInjective X
  let : QuasiIso (ambientRationalInjectiveSingleAugmentation X) :=
    ambientRationalInjectiveSingleAugmentation_quasiIso X
  have h := bh11b_relH_injective_forget (TopCat.of (ComplexPoint X)) S.compl
    ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ))
    (ambientRationalInjectiveComplex X) (ambientRationalInjectiveSingleAugmentation X) n u
  exact (congrArg (fun c => Localization.SmallShiftedHom.equiv
    (analyticQuasiIsomorphisms X) DerivedCategory.Q
      (cohomologyClassToHypercohomology X (ambientRationalInjectiveComplex X) (n : ℤ) c)) h).trans
    (bh11b_edge_kInjective X (ambientRationalInjectiveComplex X) (n : ℤ) _)
end EdgeComparison



private theorem bh11b_transport_localization {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ]
    (W : MorphismProperty C) [W.RespectsIso] [W.IsCompatibleWithShift ℤ]
    (L : C ⥤ D) [L.IsLocalization W] [L.CommShift ℤ]
    [∀ A B : C, Localization.HasSmallLocalizedShiftedHom.{1} W ℤ A B]
    {A B P Q : C} (e : A ≅ P) (f : B ≅ Q) (hf : W f.hom) (n : ℤ)
    [Localization.HasSmallLocalizedShiftedHom.{0} W ℤ P Q]
    (u : Localization.SmallShiftedHom.{0} W P Q n) :
    Localization.SmallShiftedHom.equiv W L
      ((Localization.SmallShiftedHom.mk₀.{1} W (0 : ℤ) rfl e.hom).comp
        ((Localization.SmallShiftedHom.chgUniv.{1, 0} u).comp
          (Localization.SmallShiftedHom.mk₀Inv.{1} (W := W) (0 : ℤ) rfl f.hom hf)
          (zero_add n)) (add_zero n)) =
      L.map e.hom ≫ Localization.SmallShiftedHom.equiv W L u ≫
        (shiftFunctor D n).map (L.map f.inv) := by
  rw [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_comp,
    Localization.SmallShiftedHom.equiv_chgUniv, Localization.SmallShiftedHom.equiv_mk₀,
    Localization.SmallShiftedHom.equiv_mk₀Inv]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Localization.isoOfHom,
    asIso_inv, ← CategoryTheory.Functor.map_inv, IsIso.Iso.inv_hom]

section ConstantComparison
open HodgeLean.Foundations
set_option linter.auxLemma false
variable (X : Over (Spec ↧ℂ))
local instance bh11b_constant_derived : HasDerivedCategory (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _
local instance bh11b_constant_derived_opens : HasDerivedCategory (CategoryTheory.Sheaf
  (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat) := bh11b_constant_derived X
variable [HasExt.{0} (CategoryTheory.Sheaf
  (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat)]
local instance bh11b_small_derived (A B : CochainComplex (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat) ℤ) :
    Localization.HasSmallLocalizedShiftedHom.{1}
      (HomologicalComplex.quasiIso _ ℤᵘᵖ) ℤ A B := by
  intro a b
  exact Localization.hasSmallLocalizedHom_of_isLocalization _ DerivedCategory.Q
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem bh11b_constantCohomology_inverse_apply (K : Type) [Field K] (n : ℕ) (u : H^n(X; K)) :
    (hypercohomologyAddEquivConstantCohomology K X n).symm u =
    (Localization.SmallShiftedHom.mk₀.{1} (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
      (constantIntegerSheafComplexIntIsoSingleULift X).hom).comp
      ((Localization.SmallShiftedHom.chgUniv.{1, 0} u).comp
        (Localization.SmallShiftedHom.mk₀Inv.{1} (W := analyticQuasiIsomorphisms X) (0 : ℤ) rfl
          (constantFieldSheafComplexIntIsoSingle K X).hom
          ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)) (zero_add (n : ℤ)))
      (add_zero (n : ℤ)) := by
  rfl
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem bh11b_constantCohomology_inverse (K : Type) [Field K] (n : ℕ) (u : H^n(X; K)) :
    Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
      ((hypercohomologyAddEquivConstantCohomology K X n).symm u) =
    DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingleULift X).hom ≫
      u.hom ≫ (shiftFunctor _ (n : ℤ)).map
        (DerivedCategory.Q.map (constantFieldSheafComplexIntIsoSingle K X).inv) := by
  let : ∀ A B : CochainComplex (AnalyticAdditiveSheaf X) ℤ,
      Localization.HasSmallLocalizedShiftedHom.{1} (analyticQuasiIsomorphisms X) ℤ A B :=
    analyticHasSmallLocalizedShiftedHom X
  rw [bh11b_constantCohomology_inverse_apply X K n u]
  exact bh11b_transport_localization (analyticQuasiIsomorphisms X) DerivedCategory.Q
    (constantIntegerSheafComplexIntIsoSingleULift X) (constantFieldSheafComplexIntIsoSingle K X)
    ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance) (n : ℤ) u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem bh11b_constants_injective [IsIntegral X.left] [Smooth X.hom] :
    constantsToSingularCochainComplexInt X ℚ ≫ complexSingularToAmbientInjective X =
      ambientRationalInjectiveAugmentation X := by
  change HomologicalComplex.extendMap _ _ ≫ HomologicalComplex.extendMap _ _ = _
  rw [← HomologicalComplex.extendMap_comp,
    constants_comp_singularToConstantInjectiveResolution]
  rfl

open TopCat.Sheaf

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem bh11b_support_edge_forget (S : Closeds (ComplexPoint X)) (n : ℕ)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ)) n) :
    globalSectionsToHypercohomology X (ambientRationalInjectiveComplex X) (n : ℤ)
      (HomologicalComplex.homologyMap
        (supportRestrictionSectionsComplexShortComplex (TopCat.of (ComplexPoint X)) S.compl ⊤
          (ambientRationalInjectiveComplex X)).f (n : ℤ)
        (rationalSupportAddEquivSupportedInjectiveHomology X S n u)) =
    hypercohomologyMap X (ambientRationalInjectiveAugmentation X) (n : ℤ)
      ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm
        (ComplexPoint.forgetSupport ℚ X S n u)) := by
  apply (Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X)
    DerivedCategory.Q).injective
  rw [bh11b_support_injective_localization]
  change _ = Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X)
    DerivedCategory.Q ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm
      (ComplexPoint.forgetSupport ℚ X S n u) |>.comp
      (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) 0 rfl
        (ambientRationalInjectiveAugmentation X)) (zero_add (n : ℤ)))
  rw [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_mk₀,
    bh11b_constantCohomology_inverse, bh11b_forgetSupport_hom]
  simp only [ShiftedHom.comp_mk₀, ambientRationalInjectiveSingleAugmentation,
    constantIntegerSheafComplexIntIsoSingleULift, constantIntegerSheafComplexIntIsoSingle,
    Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom,
    Functor.map_comp, Category.assoc]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem bh11b_singular_support_edge [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (S : Closeds (ComplexPoint X)) (n : ℕ)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ)) n) :
    globalSectionsToHypercohomology X (rationalSingularCochainComplex (TopCat.of (ComplexPoint X)))
      (n : ℤ) (HomologicalComplex.homologyMap
        (supportRestrictionSectionsComplexShortComplex (TopCat.of (ComplexPoint X)) S.compl ⊤
          (rationalSingularCochainComplex (TopCat.of (ComplexPoint X)))).f (n : ℤ)
        ((complexSupportedSingularInjectiveHomologyIso X S.compl ⊤ (n : ℤ)).inv
          (rationalSupportAddEquivSupportedInjectiveHomology X S n u))) =
    fieldHypercohomologySingularCochainAddEquiv ℚ X (n : ℤ)
      ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm
        (ComplexPoint.forgetSupport ℚ X S n u)) := by
  apply (Localization.SmallShiftedHom.postcompEquiv
    (W := analyticQuasiIsomorphisms X) (complexSingularToAmbientInjective X)
    ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)).injective
  change hypercohomologyMap X (complexSingularToAmbientInjective X) (n : ℤ) _ =
    hypercohomologyMap X (complexSingularToAmbientInjective X) (n : ℤ)
      (hypercohomologyMap X (constantsToSingularCochainComplexInt X ℚ) (n : ℤ) _)
  let v := (hypercohomologyAddEquivConstantCohomology ℚ X n).symm
    (ComplexPoint.forgetSupport ℚ X S n u)
  let a := (complexSupportedSingularInjectiveHomologyIso X S.compl ⊤ (n : ℤ)).inv
    (rationalSupportAddEquivSupportedInjectiveHomology X S n u)
  have h := ConcreteCategory.congr_hom
    (bh11b_supportedInjective_forget X S.compl ⊤ (n : ℤ)) a
  simp only [ConcreteCategory.comp_apply] at h
  have hi : (complexSupportedSingularInjectiveHomologyIso X S.compl ⊤ (n : ℤ)).hom a =
      rationalSupportAddEquivSupportedInjectiveHomology X S n u :=
    Iso.inv_hom_id_apply _ _
  rw [hi] at h
  have hn := globalSectionsToHypercohomology_naturality X
    (complexSingularToAmbientInjective X) (n : ℤ)
    (HomologicalComplex.homologyMap
      (supportRestrictionSectionsComplexShortComplex (TopCat.of (ComplexPoint X)) S.compl ⊤
        (rationalSingularCochainComplex (TopCat.of (ComplexPoint X)))).f (n : ℤ) a)
  have hc := (congrArg (fun k => hypercohomologyMap X k (n : ℤ) v)
    (bh11b_constants_injective X)).symm.trans
    (hypercohomologyMap_comp_apply X (constantsToSingularCochainComplexInt X ℚ)
      (complexSingularToAmbientInjective X) (n : ℤ) v)
  exact hn.symm.trans ((congrArg
    (globalSectionsToHypercohomology X (ambientRationalInjectiveComplex X) (n : ℤ))
    h.symm).trans ((bh11b_support_edge_forget X S n u).trans hc))


end ConstantComparison


/-- The supported injective class reaches the sheaf forget-support class through the edge map.
Source: Bredon, Sheaf Theory, second edition, V, cohomology with supports;
CycleClassFlatComparisonProofs, the supported injective localization comparison. -/
theorem bh11_sheaf_support_edge_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (S : Closeds (ComplexPoint X)) (n : ℕ)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ)) n) :
    globalSectionsToHypercohomology X (rationalSingularCochainComplex (TopCat.of (ComplexPoint X)))
      (n : ℤ) (HomologicalComplex.homologyMap
        (supportRestrictionSectionsComplexShortComplex (TopCat.of (ComplexPoint X)) S.compl ⊤
          (rationalSingularCochainComplex (TopCat.of (ComplexPoint X)))).f (n : ℤ)
        ((complexSupportedSingularInjectiveHomologyIso X S.compl ⊤ (n : ℤ)).inv
          (rationalSupportAddEquivSupportedInjectiveHomology X S n u))) =
    fieldHypercohomologySingularCochainAddEquiv ℚ X (n : ℤ)
      ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm
        (ComplexPoint.forgetSupport ℚ X S n u)) := by
  exact bh11b_singular_support_edge X S n u

end HodgeLean.Adapters
