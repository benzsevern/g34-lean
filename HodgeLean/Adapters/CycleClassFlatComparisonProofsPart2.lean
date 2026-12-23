module

public import HodgeLean.Adapters.CycleClassFlatComparisonProofsPart1

@[expose] public section

/-! # Proof obligations for supported flat-pullback comparison

Each declaration isolates one geometric or comparison step.
-/

noncomputable section

set_option maxRecDepth 2048
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace
open HodgeLean.RealDefs

set_option quotPrecheck false in
local notation "TopCat.Sheaf.supportH" => TopCat.Sheaf.supportH.{0, 0}

namespace HodgeLean.Adapters
section ForgetSupportComparison
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false


section EdgeComparison
open HodgeLean.Foundations TopCat.Sheaf CategoryTheory.Limits
set_option linter.auxLemma false
variable (X : Over (Spec ↧ℂ))
local instance ccm4_edge_derived : HasDerivedCategory (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory (CategoryTheory.Sheaf
  (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat) := ccm4_edge_derived X
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem ccm4_edge_kInjective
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
  rw [CycleClassFlatComparisonProofsPart1.ccm4_kInjective_localization]
  simp only [ShiftedHom.mk₀_comp]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem ccm4_forgetSupport_hom (S : Closeds (ComplexPoint X)) (n : ℕ)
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
private theorem ccm4_support_injective_localization (S : Closeds (ComplexPoint X)) (n : ℕ)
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
  have h := CycleClassFlatComparisonProofsPart1.ccm4_relH_injective_forget (TopCat.of (ComplexPoint X)) S.compl
    ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ))
    (ambientRationalInjectiveComplex X) (ambientRationalInjectiveSingleAugmentation X) n u
  exact (congrArg (fun c => Localization.SmallShiftedHom.equiv
    (analyticQuasiIsomorphisms X) DerivedCategory.Q
      (cohomologyClassToHypercohomology X (ambientRationalInjectiveComplex X) (n : ℤ) c)) h).trans
    (ccm4_edge_kInjective X (ambientRationalInjectiveComplex X) (n : ℤ) _)
end EdgeComparison

private theorem ccm4_transport_localization {C D : Type*} [Category* C] [Category* D]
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
local instance ccm4_constant_derived : HasDerivedCategory (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory (CategoryTheory.Sheaf
  (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat) := ccm4_constant_derived X
variable [HasExt.{0} (CategoryTheory.Sheaf
  (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat)]
local instance ccm4_small_derived (A B : CochainComplex (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat) ℤ) :
    Localization.HasSmallLocalizedShiftedHom.{1}
      (HomologicalComplex.quasiIso _ ℤᵘᵖ) ℤ A B := by
  intro a b
  exact Localization.hasSmallLocalizedHom_of_isLocalization _ DerivedCategory.Q
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem ccm4_constantCohomology_inverse_apply (K : Type) [Field K] (n : ℕ) (u : H^n(X; K)) :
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
private theorem ccm4_constantCohomology_inverse (K : Type) [Field K] (n : ℕ) (u : H^n(X; K)) :
    Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
      ((hypercohomologyAddEquivConstantCohomology K X n).symm u) =
    DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingleULift X).hom ≫
      u.hom ≫ (shiftFunctor _ (n : ℤ)).map
        (DerivedCategory.Q.map (constantFieldSheafComplexIntIsoSingle K X).inv) := by
  let : ∀ A B : CochainComplex (AnalyticAdditiveSheaf X) ℤ,
      Localization.HasSmallLocalizedShiftedHom.{1} (analyticQuasiIsomorphisms X) ℤ A B :=
    analyticHasSmallLocalizedShiftedHom X
  rw [ccm4_constantCohomology_inverse_apply X K n u]
  exact ccm4_transport_localization (analyticQuasiIsomorphisms X) DerivedCategory.Q
    (constantIntegerSheafComplexIntIsoSingleULift X) (constantFieldSheafComplexIntIsoSingle K X)
    ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance) (n : ℤ) u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem ccm4_constants_injective [IsIntegral X.left] [Smooth X.hom] :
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
private theorem ccm4_support_edge_forget (S : Closeds (ComplexPoint X)) (n : ℕ)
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
  rw [ccm4_support_injective_localization]
  change _ = Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X)
    DerivedCategory.Q ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm
      (ComplexPoint.forgetSupport ℚ X S n u) |>.comp
      (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) 0 rfl
        (ambientRationalInjectiveAugmentation X)) (zero_add (n : ℤ)))
  rw [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_mk₀,
    ccm4_constantCohomology_inverse, ccm4_forgetSupport_hom]
  simp only [ShiftedHom.comp_mk₀, ambientRationalInjectiveSingleAugmentation,
    constantIntegerSheafComplexIntIsoSingleULift, constantIntegerSheafComplexIntIsoSingle,
    Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom,
    Functor.map_comp, Category.assoc]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem ccm4_singular_support_edge [IsIntegral X.left] [Smooth X.hom]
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
    (CycleClassFlatComparisonProofsPart1.ccm4_supportedInjective_forget X S.compl ⊤ (n : ℤ)) a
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
    (ccm4_constants_injective X)).symm.trans
    (hypercohomologyMap_comp_apply X (constantsToSingularCochainComplexInt X ℚ)
      (complexSingularToAmbientInjective X) (n : ℤ) v)
  exact hn.symm.trans ((congrArg
    (globalSectionsToHypercohomology X (ambientRationalInjectiveComplex X) (n : ℤ))
    h.symm).trans ((ccm4_support_edge_forget X S n u).trans hc))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem ccm4_forgetSupport_singular [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (S : Closeds (ComplexPoint X)) (n : ℕ)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ)) n) :
    singularToFieldCohomology ℚ X n
      (cohomologyMap ℚ n
        (TopCat.ofHom ⟨(Homeomorph.Set.univ (ComplexPoint X)).symm,
          (Homeomorph.Set.univ (ComplexPoint X)).symm.continuous⟩)
        (relativeCohomologyToAbsolute ℚ
          (neighborhoodSupportComplementPair Set.univ (S : Set (ComplexPoint X))) n
          (supportedSingularClass X S n u))) = ComplexPoint.forgetSupport ℚ X S n u := by
  let Y := TopCat.of (ComplexPoint X)
  let (V : Opens (ComplexPoint X)) : ParacompactSpace V := openParacompactSpace X V
  let a := (complexSupportedSingularInjectiveHomologyIso X S.compl ⊤ (n : ℤ)).inv
    (rationalSupportAddEquivSupportedInjectiveHomology X S n u)
  change singularToFieldCohomology ℚ X n
    (cohomologyMap ℚ n _ (relativeCohomologyToAbsolute ℚ _ n
      (supportedRationalSingularSectionCohomologyEquivSupportComplement Y S S.isClosed ⊤ n a))) = _
  rw [CycleClassFlatComparisonProofsPart1.ccm4_supportComplement_toAbsolute]
  have hraw := (CycleClassFlatComparisonProofsPart1.ccm4_supported_raw_homology Y S.compl n a).trans
    (CycleClassFlatComparisonProofsPart1.ccm4_rawToSections_global_homology X n _)
  have he := (congrArg
    (globalSectionsToHypercohomology X
      (rationalSingularCochainComplex (TopCat.of (ComplexPoint X))) (n : ℤ)) hraw).symm.trans
    (ccm4_singular_support_edge X S n u)
  exact (congrArg (fun w => (hypercohomologyAddEquivConstantCohomology ℚ X n)
    ((fieldHypercohomologySingularCochainAddEquiv ℚ X (n : ℤ)).symm w)) he).trans
    (by rw [AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply])

end ConstantComparison


end ForgetSupportComparison

set_option maxHeartbeats 400000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I*, §11,
functoriality of cohomology with supports. -/
theorem ccm4_forgetSupport_supportedPullback_aux {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (S : Closeds (ComplexPoint Z)) (n : ℕ) (u :
      TopCat.Sheaf.supportH (TopCat.of (ComplexPoint Z)) S
        ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Z))).obj
          (AddCommGrpCat.of ℚ)) n) :
    ComplexPoint.forgetSupport ℚ X (ccm4_inverseAnalyticSupport f S) n
        (ccm4_supportedPullback f S n u) =
      homPullback f n (ComplexPoint.forgetSupport ℚ Z S n u) := by
  apply (cupComparison X n).injective
  have hcmp (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom]
      [IsProjective Y.hom] (T : Closeds (ComplexPoint Y))
      (v : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint Y)) T
        ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj
          (AddCommGrpCat.of ℚ)) n) :
      cupComparison Y n (ComplexPoint.forgetSupport ℚ Y T n v) =
        cohomologyMap ℚ n
          (TopCat.ofHom ⟨(Homeomorph.Set.univ (ComplexPoint Y)).symm,
            (Homeomorph.Set.univ (ComplexPoint Y)).symm.continuous⟩)
          (relativeCohomologyToAbsolute ℚ
            (neighborhoodSupportComplementPair Set.univ (T : Set (ComplexPoint Y))) n
            (supportedSingularClass Y T n v)) := by
    let (V : Opens (ComplexPoint Y)) : ParacompactSpace V :=
      openParacompactSpace Y V
    apply (HodgeLean.Foundations.spec_singularToFieldCohomology_bijective ℚ Y n).injective
    exact (congrArg (HodgeLean.Foundations.singularToFieldCohomology ℚ Y n)
      (CycleClassFlatComparisonProofsPart1.ccm4_cupComparison_eq_raw Y n (ComplexPoint.forgetSupport ℚ Y T n v))).trans
      ((singularToFieldCohomology_rationalCohomologyLinearEquivSingular Y n
        (ComplexPoint.forgetSupport ℚ Y T n v)).trans
        (ccm4_forgetSupport_singular Y T n v).symm)
  change _ = cupComparison X n ((cupComparison X n).symm
    (cohomologyMap ℚ n (TopCat.ofHom (Point.continuousMap f))
      (cupComparison Z n (ComplexPoint.forgetSupport ℚ Z S n u))))
  rw [LinearEquiv.apply_symm_apply]
  exact (hcmp X (ccm4_inverseAnalyticSupport f S) (ccm4_supportedPullback f S n u)).trans
    ((CycleClassFlatComparisonProofsPart1.ccm4_supportedPullback_univToAbsolute f S n u).trans
      (congrArg (cohomologyMap ℚ n (TopCat.ofHom (Point.continuousMap f)))
        (hcmp Z S u).symm))


open scoped TensorProduct in
private theorem ccm4_flat_unramified_reduced_domain
    (R A : Type*) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] [Module.Flat R A] [Algebra.FormallyUnramified R A] : _root_.IsReduced A := by
  let K := FractionRing R
  have : _root_.IsReduced (K ⊗[R] A) := Algebra.FormallyUnramified.isReduced_of_field K _
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K))

private theorem ccm4_smooth_reduced_domain
    (R A : Type*) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] : _root_.IsReduced A := by
  constructor
  intro x hx
  apply eq_zero_of_localization x
  intro p hp
  letI := hp
  obtain ⟨f, hf, n, hAlg, hTower, hEtale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := p)
  letI := hAlg
  letI := hTower
  letI := hEtale
  have : _root_.IsReduced (Localization.Away f) :=
    ccm4_flat_unramified_reduced_domain (MvPolynomial (Fin n) R) _
  have hz := (hx.map (algebraMap A (Localization.Away f))).eq_zero
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
    (Localization.Away f) x).mp hz
  obtain ⟨k, hk⟩ := m.property
  apply (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) x).mpr
  refine ⟨⟨m, ?_⟩, hm⟩
  change (m : A) ∉ p
  rw [← hk]
  exact p.primeCompl.pow_mem hf k

private theorem ccm4_smooth_reduced_integral {X Y : Scheme} (f : X ⟶ Y)
    [IsIntegral Y] [Smooth f] : AlgebraicGeometry.IsReduced X := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨U, hU, V, hV, hxV, e, _⟩ := Smooth.exists_isStandardSmooth f x
  have : Nonempty U := ⟨⟨f x, e hxV⟩⟩
  algebraize [(f.appLE U V e).hom]
  have : Algebra.Smooth Γ(Y, U) Γ(X, V) := by
    rw [← RingHom.smooth_algebraMap]
    exact f.smooth_appLE hU hV e
  have : _root_.IsReduced Γ(X, V) := ccm4_smooth_reduced_domain Γ(Y, U) Γ(X, V)
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxV⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  exact isReduced_localizationPreserves (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) inferInstance

private theorem ccm4_inverseIdeal_isReduced {X Z : Scheme}
    (f : X ⟶ Z) [Smooth f] (x : Z) :
    IsReduced (ccm3_inverseIdeal f x).subscheme := by
  have : IsIntegral (ccm3_primeIdeal Z x).subscheme :=
    inferInstanceAs (IsIntegral (cycleComponent Z x))
  have : IsReduced (CategoryTheory.Limits.pullback f
      (ccm3_primeIdeal Z x).subschemeι) :=
    ccm4_smooth_reduced_integral (CategoryTheory.Limits.pullback.snd _ _)
  exact ObjectProperty.prop_of_iso (fun Y : Scheme => IsReduced Y)
    ((ccm3_primeIdeal Z x).comapIso f).symm inferInstance

private theorem ccm4_genericLength_eq_one_of_isReduced {X Z : Scheme}
    (f : X ⟶ Z) (x : Z) [IsReduced (ccm3_inverseIdeal f x).subscheme]
    (y : (ccm3_inverseIdeal f x).subscheme)
    (hy : closure ({y} : Set (ccm3_inverseIdeal f x).subscheme) ∈
      irreducibleComponents (ccm3_inverseIdeal f x).subscheme) :
    ccm3_genericLength f x y = 1 := by
  have hfield := isField_stalk_of_closure_mem_irreducibleComponents
    (ccm3_inverseIdeal f x).subscheme y hy
  letI := hfield.toField
  exact Module.length_eq_one _ _

open scoped Classical in
private theorem ccm4_flatPullbackPrime_eq_component_sum
    {X Z : Scheme} (f : X ⟶ Z) [Smooth f] (x : Z) :
    ccm3_flatPullbackPrime f x =
      ∑ᶠ y : (ccm3_inverseIdeal f x).subscheme,
        if closure ({y} : Set (ccm3_inverseIdeal f x).subscheme) ∈
            irreducibleComponents (ccm3_inverseIdeal f x).subscheme then
          Function.locallyFinsuppWithin.single
            ((ccm3_inverseIdeal f x).subschemeι y) (1 : ℚ)
        else 0 := by
  classical
  have := ccm4_inverseIdeal_isReduced f x
  unfold ccm3_flatPullbackPrime
  apply finsum_congr
  intro y
  split_ifs with hy
  · rw [ccm4_genericLength_eq_one_of_isReduced f x y hy]
    rfl
  · rfl

private theorem ccm4_flatPullbackPrime_coeff_eq_one_of_isReduced
    {X Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (f : X ⟶ Z) (x : Z.left) [IsReduced (ccm3_inverseIdeal f.left x).subscheme]
    (z : X.left) (hz : ccm3_flatPullbackPrime f.left x z ≠ 0) :
    ccm3_flatPullbackPrime f.left x z = 1 := by
  obtain ⟨y, rfl, hy⟩ := (ccm3_flatPullbackPrime_support f x z).mp hz
  rw [ccm3_flatPullbackPrime_coeff f x y hy,
    ccm4_genericLength_eq_one_of_isReduced f.left x y hy]
  rfl

private theorem ccm4_flatPullbackPrime_coeff_eq_one_of_smooth
    {X Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (x : Z.left)
    (z : X.left) (hz : ccm3_flatPullbackPrime f.left x z ≠ 0) :
    ccm3_flatPullbackPrime f.left x z = 1 := by
  have := ccm4_inverseIdeal_isReduced f.left x
  exact ccm4_flatPullbackPrime_coeff_eq_one_of_isReduced f x z hz

private theorem ccm4_chartNormalProjectionCoclass_pullback
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℕ)
    (e : OpenPartialHomeomorph M (E × (Fin c → ℂ)))
    (d : OpenPartialHomeomorph N (F × (Fin c → ℂ)))
    (S : Set M) (T : Set N)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hT : ∀ y ∈ d.source, y ∈ T ↔ (d y).2 = 0)
    (V : Set M) (W : Set N) (hV : V ⊆ e.source) (hW : W ⊆ d.source)
    (φ : neighborhoodSupportComplementPair V S ⟶ neighborhoodSupportComplementPair W T)
    (hφ : ∀ y : V, (d (TopPair.Hom.fst φ y).1).2 = (e y.1).2) :
    relativeCohomologyMap ℚ (2 * c) φ
      (chartNormalProjectionCoclass F c d T hT W hW) =
        chartNormalProjectionCoclass E c e S hS V hV := by
  have hcomp : φ ≫ chartNormalProjectionPair F c d T hT W hW =
      chartNormalProjectionPair E c e S hS V hV := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext y
      apply Subtype.ext
      change (d (TopPair.Hom.snd φ y).1.1).2 = (e y.1.1).2
      have hw : (TopPair.Hom.snd φ y).1 = TopPair.Hom.fst φ y.1 :=
        TopPair.Hom.w_apply φ y
      rw [hw]
      exact hφ y.1
    · ext y
      exact hφ y
  unfold chartNormalProjectionCoclass
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp]

private theorem ccm4_supportedSingularClass_weighted_sum
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {ι : Type*} (S : ι → Closeds (ComplexPoint X))
    (T : Closeds (ComplexPoint X)) (h : ∀ i, S i ≤ T) (n : ℕ)
    (a : ι → ℚ)
    (u : ∀ i, TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) (S i)
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) n) :
    supportedSingularClass X T n (∑ᶠ i, a i • supportEnlarge X (h i) n (u i)) =
      ∑ᶠ i, a i • relativeCohomologyMap ℚ n
        (neighborhoodSupportEnlargePairMap _ (SetLike.coe_subset_coe.mpr (h i)))
        (supportedSingularClass X (S i) n (u i)) := by
  rw [(supportedSingularClass X T n).map_finsum]
  apply finsum_congr
  intro i
  rw [map_rat_smul, supportedSingularClass_restrict]

private theorem ccm4_supportedSingularClass_smooth_component_sum
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (q : ℕ) (x : Z.left)
    (hx : Order.coheight x = q)
    (h : ∀ z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
      cycleComponentAnalyticClosedSupport X z.1 ≤
        ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x)) :
    supportedSingularClass X
        (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x)) (2 * q)
        (∑ᶠ z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
          ccm3_flatPullbackPrime f.left x z.1 • supportEnlarge X (h z) (2 * q)
            (cycleComponentSupportedInjectiveClass X z.1
              (ccm3_flatPullbackPrime_codimension f q x hx z.1 z.2))) =
      ∑ᶠ z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
        relativeCohomologyMap ℚ (2 * q)
          (neighborhoodSupportEnlargePairMap _ (SetLike.coe_subset_coe.mpr (h z)))
          (supportedSingularClass X (cycleComponentAnalyticClosedSupport X z.1) (2 * q)
            (cycleComponentSupportedInjectiveClass X z.1
              (ccm3_flatPullbackPrime_codimension f q x hx z.1 z.2))) := by
  rw [ccm4_supportedSingularClass_weighted_sum]
  apply finsum_congr
  intro z
  rw [ccm4_flatPullbackPrime_coeff_eq_one_of_smooth f x z.1 z.2, one_smul]

private theorem ccm4_splitSubmersion_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {g : E → F} {A : E →L[ℂ] F} {a : E}
    (hg : HasStrictFDerivAt g A a) (B : F →L[ℂ] E)
    (hAB : A.comp B = ContinuousLinearMap.id ℂ F) :
    ∃ e : OpenPartialHomeomorph E (F × A.ker),
      a ∈ e.source ∧ ∀ y : E, (e y).1 = g y := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let L := (B.splitKernelEquiv A hAB).symm
  let K : E →L[ℂ] A.ker :=
    (ContinuousLinearMap.snd ℂ F A.ker).comp L.toContinuousLinearMap
  have hd : HasStrictFDerivAt (fun y => (g y, K y)) L.toContinuousLinearMap a := by
    convert hg.prodMk K.hasStrictFDerivAt using 1
    ext y <;> rfl
  exact ⟨hd.toOpenPartialHomeomorph _, hd.mem_toOpenPartialHomeomorph_source,
    fun _ => rfl⟩


private theorem ccm4_splitSubmersion_support_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {g : E → F} {A : E →L[ℂ] F} {a : E}
    (hg : HasStrictFDerivAt g A a) (B : F →L[ℂ] E)
    (hAB : A.comp B = ContinuousLinearMap.id ℂ F) :
    ∃ e : OpenPartialHomeomorph E (F × A.ker),
      a ∈ e.source ∧ (∀ y : E, (e y).1 = g y) ∧
      ∀ S : Set F, e '' (e.source ∩ g ⁻¹' S) =
        e.target ∩ S ×ˢ (Set.univ : Set A.ker) := by
  obtain ⟨e, ha, he⟩ := ccm4_splitSubmersion_chart hg B hAB
  refine ⟨e, ha, he, fun S => ?_⟩
  ext w
  constructor
  · rintro ⟨y, ⟨hy, hS⟩, rfl⟩
    exact ⟨e.map_source hy, (he y).symm ▸ hS, Set.mem_univ _⟩
  · rintro ⟨hw, hS, _⟩
    refine ⟨e.symm w, ⟨e.map_target hw, ?_⟩, e.right_inv hw⟩
    change g (e.symm w) ∈ S
    rw [← he, e.right_inv hw]
    exact hS


private theorem ccm4_smooth_relative_etale_coordinates
    {X Z : Scheme} (f : X ⟶ Z) [Smooth f] (y : X) :
    ∃ (U : Z.Opens) (V : X.Opens) (_ : IsAffineOpen U) (_ : IsAffineOpen V)
      (hVU : V ≤ f ⁻¹ᵁ U), y ∈ V ∧
      ∃ (n : ℕ) (g : MvPolynomial (Fin n) Γ(Z, U) →+* Γ(X, V)),
        g.comp MvPolynomial.C = (f.appLE U V hVU).hom ∧ g.Etale := by
  obtain ⟨U, hU, V, hV, hy, hVU, hf⟩ := Smooth.exists_isStandardSmooth f y
  obtain ⟨n, g, hg, hEtale⟩ := hf.exists_etale_mvPolynomial
  exact ⟨U, V, hU, hV, hVU, hy, n, g, hg, hEtale⟩


private theorem ccm4_inverseAnalyticSupport_eq_component_union
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (x : Z.left) :
    (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x) :
        Set (ComplexPoint X)) =
      ⋃ z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
        (cycleComponentAnalyticClosedSupport X z.1 : Set (ComplexPoint X)) := by
  let I := ccm3_inverseIdeal f.left x
  have hrange : Set.range I.subschemeι = f.left ⁻¹' closure ({x} : Set Z.left) := by
    rw [I.range_subschemeι]
    simp only [I, ccm3_inverseIdeal, Scheme.IdealSheafData.support_comap,
      ccm3_primeIdeal]
    rfl
  ext a
  change f.left a.underlying ∈ closure ({x} : Set Z.left) ↔ _
  constructor
  · intro ha
    have har : a.underlying ∈ Set.range I.subschemeι := by
      rw [hrange]
      exact ha
    obtain ⟨b, hb⟩ := har
    let C := irreducibleComponent b
    have hC : C ∈ irreducibleComponents I.subscheme :=
      irreducibleComponent_mem_irreducibleComponents b
    let y := hC.1.genericPoint
    have hy : closure ({y} : Set I.subscheme) = C :=
      hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hC)
    have hz : ccm3_flatPullbackPrime f.left x (I.subschemeι y) ≠ 0 :=
      (ccm3_flatPullbackPrime_support f x _).mpr ⟨y, rfl, hy ▸ hC⟩
    apply Set.mem_iUnion.mpr
    refine ⟨⟨I.subschemeι y, hz⟩, ?_⟩
    change a.underlying ∈ closure ({I.subschemeι y} : Set X.left)
    rw [← hb]
    have hbc : b ∈ closure ({y} : Set I.subscheme) := hy.symm ▸ mem_irreducibleComponent
    have him := image_closure_subset_closure_image I.subschemeι.continuous
      (s := ({y} : Set I.subscheme))
    simpa only [Set.image_singleton] using him ⟨b, hbc, rfl⟩
  · intro ha
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp ha
    obtain ⟨y, heq, hy⟩ := (ccm3_flatPullbackPrime_support f x z.1).mp z.2
    change a.underlying ∈ closure ({z.1} : Set X.left) at hz
    have hclosed : IsClosed (f.left ⁻¹' closure ({x} : Set Z.left)) :=
      isClosed_closure.preimage f.left.continuous
    apply (hclosed.closure_subset_iff.mpr ?_) hz
    rw [Set.singleton_subset_iff, ← heq, ← hrange]
    exact ⟨y, rfl⟩


private theorem ccm4_generic_component_isolation
    {Y : Type*} [TopologicalSpace Y] [T0Space Y]
    (hfin : (irreducibleComponents Y).Finite)
    (y : Y) (hy : closure ({y} : Set Y) ∈ irreducibleComponents Y) :
    ∃ U : Opens Y, y ∈ U ∧ (U : Set Y) ⊆ closure ({y} : Set Y) ∧
      ∀ z : Y, closure ({z} : Set Y) ∈ irreducibleComponents Y →
        z ≠ y → Disjoint (U : Set Y) (closure ({z} : Set Y)) := by
  let C := closure ({y} : Set Y)
  let A := irreducibleComponents Y \ {C}
  have hclosed : IsClosed (⋃₀ A) := by
    rw [Set.sUnion_eq_biUnion]
    exact hfin.sdiff.isClosed_biUnion fun D hD =>
      isClosed_of_mem_irreducibleComponents D hD.1
  let U : Opens Y := ⟨(⋃₀ A)ᶜ, hclosed.isOpen_compl⟩
  have hyU : y ∈ U := by
    rintro ⟨D, hD, hyD⟩
    have hsub : C ⊆ D := (isClosed_of_mem_irreducibleComponents D hD.1).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hyD)
    have hDC : D = C := Set.Subset.antisymm (hy.2 hD.1.1 hsub) hsub
    exact hD.2 (Set.mem_singleton_iff.mpr hDC)
  refine ⟨U, hyU, ?_, ?_⟩
  · have hcl := closure_sUnion_irreducibleComponents_sdiff_singleton hfin C hy
    change (U : Set Y) ⊆ C
    rw [← hcl]
    exact subset_closure
  · intro z hz hzy
    apply Set.disjoint_left.mpr
    intro a ha haz
    apply ha
    refine Set.mem_sUnion.mpr ⟨closure ({z} : Set Y), ⟨hz, ?_⟩, haz⟩
    intro heq
    apply hzy
    exact (inseparable_iff_closure_eq.mpr (Set.mem_singleton_iff.mp heq)).eq

private theorem ccm4_inverse_component_isolating_open
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (x : Z.left)
    (y : (ccm3_inverseIdeal f.left x).subscheme)
    (hy : closure ({y} : Set (ccm3_inverseIdeal f.left x).subscheme) ∈
      irreducibleComponents (ccm3_inverseIdeal f.left x).subscheme) :
    ∃ V : X.left.Opens, (ccm3_inverseIdeal f.left x).subschemeι y ∈ V ∧
      Point.overOpen V ∩
          (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x) :
            Set (ComplexPoint X)) =
        Point.overOpen V ∩
          (cycleComponentAnalyticClosedSupport X
            ((ccm3_inverseIdeal f.left x).subschemeι y) : Set (ComplexPoint X)) := by
  let I := ccm3_inverseIdeal f.left x
  let Y := I.subscheme
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have : CompactSpace X.left := (quasiCompact_iff_compactSpace X.hom).mp inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace I.subschemeι).mp inferInstance
  let : IsNoetherian Y := { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  obtain ⟨U, hyU, hUC, _⟩ := ccm4_generic_component_isolation
    (Y := Y) NoetherianSpace.finite_irreducibleComponents y hy
  obtain ⟨W, hW, hWU⟩ := I.subschemeι.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp U.isOpen
  let V : X.left.Opens := ⟨W, hW⟩
  have hrange : Set.range I.subschemeι = f.left ⁻¹' closure ({x} : Set Z.left) := by
    rw [I.range_subschemeι]
    simp only [I, ccm3_inverseIdeal, Scheme.IdealSheafData.support_comap, ccm3_primeIdeal]
    rfl
  have him : I.subschemeι '' closure ({y} : Set Y) =
      closure ({I.subschemeι y} : Set X.left) := by
    rw [← I.subschemeι.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous
      I.subschemeι.continuous, Set.image_singleton]
  refine ⟨V, ?_, ?_⟩
  · change y ∈ I.subschemeι ⁻¹' W
    rw [hWU]
    exact hyU
  · ext a
    change (a.underlying ∈ W ∧ f.left a.underlying ∈ closure ({x} : Set Z.left)) ↔
      (a.underlying ∈ W ∧ a.underlying ∈ closure ({I.subschemeι y} : Set X.left))
    constructor
    · rintro ⟨haW, ha⟩
      refine ⟨haW, ?_⟩
      have har : a.underlying ∈ Set.range I.subschemeι := by
        rw [hrange]
        exact ha
      obtain ⟨b, hb⟩ := har
      have hbU : b ∈ U := by
        change b ∈ (U : Set Y)
        rw [← hWU]
        change I.subschemeι b ∈ W
        rw [hb]
        exact haW
      rw [← him]
      exact ⟨b, hUC hbU, hb⟩
    · rintro ⟨haW, ha⟩
      refine ⟨haW, ?_⟩
      rw [← him] at ha
      obtain ⟨b, _, hb⟩ := ha
      have har : a.underlying ∈ Set.range I.subschemeι := ⟨b, hb⟩
      rw [hrange] at har
      exact har

open Filter Topology

private theorem ccm4_chart_composition_eventually
    (X Y Z : Over (Spec ↧ℂ)) (f : X ⟶ Y) (g : Y ⟶ Z)
    (d e k : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension e Y.hom] [SmoothOfRelativeDimension k Z.hom]
    (z : ComplexPoint X) :
    (inclusionInComplexCharts Z Y g e k (Point.map f z) ∘
      inclusionInComplexCharts Y X f d e z) =ᶠ[𝓝 (localChart X d z z)]
        inclusionInComplexCharts Z X (f ≫ g) d k z := by
  let a := localChart X d z z
  have hcont : ContinuousAt
      (fun v => Point.map f ((localChart X d z).symm v)) a :=
    (Point.continuous_map f).continuousAt.comp
      ((localChart X d z).continuousAt_symm
        ((localChart X d z).map_source (mem_localChart_source X d z)))
  have hm : Point.map f ((localChart X d z).symm a) ∈
      (localChart Y e (Point.map f z)).source := by
    rw [(localChart X d z).left_inv (mem_localChart_source X d z)]
    exact mem_localChart_source Y e (Point.map f z)
  have he := hcont ((localChart Y e (Point.map f z)).open_source.mem_nhds hm)
  filter_upwards [he] with v hv
  dsimp only [Function.comp_def, inclusionInComplexCharts]
  rw [(localChart Y e (Point.map f z)).left_inv hv]
  simp only [Point.map_comp_apply]

private theorem ccm4_chart_derivative_comp
    (X Y Z : Over (Spec ↧ℂ)) (f : X ⟶ Y) (g : Y ⟶ Z)
    (d e k : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension e Y.hom] [SmoothOfRelativeDimension k Z.hom]
    (z : ComplexPoint X) :
    (fderiv ℂ (inclusionInComplexCharts Z Y g e k (Point.map f z))
      (localChart Y e (Point.map f z) (Point.map f z))).comp
      (fderiv ℂ (inclusionInComplexCharts Y X f d e z) (localChart X d z z)) =
    fderiv ℂ (inclusionInComplexCharts Z X (f ≫ g) d k z) (localChart X d z z) := by
  have hf := (analyticAt_inclusionInComplexCharts Y X f d e z).differentiableAt.hasFDerivAt
  have hg := (analyticAt_inclusionInComplexCharts Z Y g e k (Point.map f z)).differentiableAt.hasFDerivAt
  rw [← inclusionInComplexCharts_at_center Y X f d e z] at hg
  simpa only [inclusionInComplexCharts_at_center] using ((hg.comp _ hf).congr_of_eventuallyEq
    (ccm4_chart_composition_eventually X Y Z f g d e k z).symm).fderiv.symm

private theorem ccm4_chart_derivative_id
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (z : ComplexPoint X) :
    fderiv ℂ (inclusionInComplexCharts X X (𝟙 X) d d z) (localChart X d z z) =
      ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
  have he : inclusionInComplexCharts X X (𝟙 X) d d z =ᶠ[𝓝 (localChart X d z z)] id := by
    filter_upwards [(localChart X d z).open_target.mem_nhds
      ((localChart X d z).map_source (mem_localChart_source X d z))] with v hv
    exact (localChart X d z).right_inv hv
  exact ((hasFDerivAt_id (localChart X d z z)).congr_of_eventuallyEq he).fderiv

private theorem ccm4_chart_derivative_rightInverse_of_section
    (X Y : Over (Spec ↧ℂ)) (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
    (d e : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension e Y.hom] (z : ComplexPoint Y) :
    (fderiv ℂ (inclusionInComplexCharts Y X f d e (Point.map s z))
      (localChart X d (Point.map s z) (Point.map s z))).comp
      (fderiv ℂ (inclusionInComplexCharts X Y s e d z) (localChart Y e z z)) =
        ContinuousLinearMap.id ℂ (Fin e → ℂ) := by
  rw [ccm4_chart_derivative_comp Y X Y s f e d e z, hs,
    ccm4_chart_derivative_id]

/-- Smooth pullback of a normalized supported prime class is the sum of the
inverse-image component classes, weighted by their generic lengths. The coefficients
are those of `ccm3_flatPullbackPrime`, identified by `ccm3_flatPullbackPrime_coeff`.
Source: Fulton, *Intersection Theory*, second edition, §1.7 and §19.1;
Voisin, *Hodge Theory and Complex Algebraic Geometry I*, §11, smooth pullback of cycle classes. -/
theorem ccm4_supportedPullback_prime_aux {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (q : ℕ) (x : Z.left)
    (hx : Order.coheight x = q) :
    ccm4_supportedPullback f (cycleComponentAnalyticClosedSupport Z x) (2 * q)
        (cycleComponentSupportedInjectiveClass Z x hx) =
      ∑ᶠ z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
        ccm3_flatPullbackPrime f.left x z.1 •
          supportEnlarge X (ccm4_flatPullbackPrime_support_le_aux f x z.1 z.2) (2 * q)
            (cycleComponentSupportedInjectiveClass X z.1
              (ccm3_flatPullbackPrime_codimension f q x hx z.1 z.2)) :=
  ccm5_ccm4_supportedPullback_prime_aux f q x hx


end HodgeLean.Adapters
