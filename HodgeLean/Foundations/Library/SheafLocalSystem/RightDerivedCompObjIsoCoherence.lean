/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: Stacks, https://github.com/AxiomMath/Stacks
Commit: c496df0d9beea9deaeabcea8492605f9a0a2313b
File: StacksFrontier/AlgebraicGeometry/Properties/ExtendFiniteType/LerayDegreewise.lean
  The upstream file, and the LICENSE file of the project, have no copyright line.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Ported.Stacks.StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.LerayDegreewise
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf
public import HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeNaturality

@[expose] public section

/-!
# Coherence of the degreewise comparison of a composite of derived functors (named missing inputs of G3b-1b)

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the deck action on `(R¹a_*K)_b = H¹(C_b; K)`, read through proper base
change and Leray for a composite).

The ported `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n : R^n(G ∘ F)(M) ≅ R^nG(F M)` is
built through derived categories and the port states only its definition; Its naturality in
`M` is separate. Reading C6's comparison along a homeomorphism on a stalk, through F1's proper base change
(`ProperBaseChangeDeck.FibreDeckIdentity`), needs three more coherences, stated here as `Prop`s with no claim:

* `RightDerivedCompObjIsoAssoc`: associativity for `F₁ ⋙ F₂` then `G`;
* `RightDerivedCompObjIsoPostcompose`: compatibility with the ported `rightDerivedPostcomposeIso` of an exact functor `S`
  (F1 uses it for the stalk functor);
* `RightDerivedCompObjIsoInnerNaturality`: naturality along an isomorphism `F ≅ F'` of the inner functor.

Naturality in the outer functor, is `RightDerivedCompObjIsoHomNaturality` (`ParabolicFibreDerived.lean`).
Scope: general homological algebra (abelian categories with enough injectives); no G34 term.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedCompObjIsoCoherence

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Assoc

variable {C D₁ D₂ E : Type*} [Category* C] [Category* D₁] [Category* D₂] [Category* E]
  [Abelian C] [Abelian D₁] [Abelian D₂] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D₁] [HasDerivedCategory D₂] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D₁] [EnoughInjectives D₂]

/-- **Associativity of the degreewise comparison** (a named missing input, no claim): the comparison for `F₁ ⋙ F₂`
then `G` is the comparison for `F₁` then `F₂ ⋙ G`, followed by the comparison for `F₂` then `G` at `F₁ M`. Source:
The Stacks Project (2026 online edition), Tag 015M (the comparison of a composite of derived functors; citation not
checked against the text); ported `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`. -/
def RightDerivedCompObjIsoAssoc (F₁ : C ⥤ D₁) (F₂ : D₁ ⥤ D₂) (G : D₂ ⥤ E) [F₁.Additive] [F₂.Additive]
    [G.Additive] (h₁₂ : ∀ I : C, Injective I → G.rightAcyclic ((F₁ ⋙ F₂).obj I))
    (h₁ : ∀ I : C, Injective I → (F₂ ⋙ G).rightAcyclic (F₁.obj I))
    (h₂ : ∀ I : D₁, Injective I → G.rightAcyclic (F₂.obj I)) (M : C) (hM₁₂ : (F₁ ⋙ F₂).rightAcyclic M)
    (hM₁ : F₁.rightAcyclic M) (hM₂ : F₂.rightAcyclic (F₁.obj M)) (n : ℕ) : Prop :=
  (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (F₁ ⋙ F₂) G h₁₂ M hM₁₂ n).hom =
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F₁ (F₂ ⋙ G) h₁ M hM₁ n).hom ≫
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F₂ G h₂ (F₁.obj M) hM₂ n).hom

end Assoc

section Postcompose

variable {C D E A : Type*} [Category* C] [Category* D] [Category* E] [Category* A]
  [Abelian C] [Abelian D] [Abelian E] [Abelian A]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [HasDerivedCategory A]
  [EnoughInjectives C] [EnoughInjectives D]

/-- **The degreewise comparison commutes with an exact functor** (a named missing input, no claim): applying an exact
functor `S` to the comparison for `F` then `G` and identifying `S ∘ R^nG` with `R^n(S ∘ G)` gives the comparison for
`F` then `G ⋙ S`.
Source: The Stacks Project (2026 online edition), Tag 015M (citation not checked against the text); ported
`Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso` and
`Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`. -/
def RightDerivedCompObjIsoPostcompose (F : C ⥤ D) (G : D ⥤ E) (S : E ⥤ A) [F.Additive] [G.Additive] [S.Additive]
    [S.PreservesHomology] (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I))
    (hFGS : ∀ I : C, Injective I → (G ⋙ S).rightAcyclic (F.obj I)) (M : C) (hM : F.rightAcyclic M) (n : ℕ) :
    Prop :=
  S.map (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n).hom ≫
      (Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso (F := G) S n).hom.app (F.obj M) =
    (Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso (F := F ⋙ G) S n).hom.app M ≫
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F (G ⋙ S) hFGS M hM n).hom

end Postcompose

section Inner

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D]

omit [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives C]
  [EnoughInjectives D] in
/-- On bounded below homotopy categories, the transformation induced by `β ▷ G` is `G` applied to the one induced by
`β`, read through the identifications `(F ⋙ G)_* ≅ F_* ⋙ G_*` (degreewise both are `G(β_{K^i})`).
Source: Mathlib `Functor.mapHomotopyCategoryPlusCompIso`, `Functor.mapHomologicalComplexCompIso`; ported
`Functor.mapHomotopyCategoryPlusNatTrans`. -/
theorem mapHomotopyCategoryPlusNatTrans_whiskerRight_comp {F F' : C ⥤ D} [F.Additive] [F'.Additive] (G : D ⥤ E)
    [G.Additive] (β : F ⟶ F') (K : HomotopyCategory.Plus C) :
    (Functor.mapHomotopyCategoryPlusNatTrans (Functor.whiskerRight β G)).app K ≫
        (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F' ⋙ G))).inv.app K =
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K ≫
        G.mapHomotopyCategoryPlus.map ((Functor.mapHomotopyCategoryPlusNatTrans β).app K) := by
  ext : 1
  obtain ⟨⟨K'⟩, _⟩ := K
  change (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Functor.whiskerRight β G) (ComplexShape.up ℤ)).app K') ≫
      (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Iso.refl (F' ⋙ G)).inv (ComplexShape.up ℤ)).app K') =
    (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Iso.refl (F ⋙ G)).inv (ComplexShape.up ℤ)).app K') ≫
      (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app K'))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext i
  simp

/-- **The canonical comparison `R(G ∘ F) ⟶ RG ∘ RF` is natural in `F`.** For `β : F ⟶ F'`, the transformation of
right derived functors induced by `β ▷ G`, followed by the comparison for `F'`, is the comparison for `F` followed by
`Rβ ▷ RG`. Source: The Stacks Project (2026 online edition), Tag 05T2 (the comparison transformation; citation not
checked against the text); ported `Functor.rightDerivedFunctorPlusComp_fac_app`,
`Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app`; Mathlib `Functor.rightDerived_ext`. -/
theorem rightDerivedFunctorPlusComp_naturality_left {F F' : C ⥤ D} [F.Additive] [F'.Additive] (G : D ⥤ E)
    [G.Additive] (β : F ⟶ F') :
    Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans (Functor.whiskerRight β G) ≫
        Functor.rightDerivedFunctorPlusComp F' G =
      Functor.rightDerivedFunctorPlusComp F G ≫
        Functor.whiskerRight (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans β) G.rightDerivedFunctorPlus := by
  refine Functor.rightDerived_ext (F ⋙ G).rightDerivedFunctorPlus (F ⋙ G).rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso C) _ _ _ ?_
  ext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  have hn := G.rightDerivedFunctorPlusUnith.naturality ((Functor.mapHomotopyCategoryPlusNatTrans β).app K)
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app (Functor.whiskerRight β G) K),
    Functor.rightDerivedFunctorPlusComp_fac_app F' G K,
    reassoc_of% (Functor.rightDerivedFunctorPlusComp_fac_app F G K),
    ← Functor.map_comp, Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app β K, Functor.map_comp,
    reassoc_of% hn.symm, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    mapHomotopyCategoryPlusNatTrans_whiskerRight_comp]

/-- **The degreewise comparison is natural along an isomorphism of the inner functor** (a named missing input, no
claim): for `β : F ≅ F'`, `R^n(β ∘ G)` followed by the comparison for `F'` is the comparison for `F` followed by
`R^nG(β_M)`. Source: The Stacks Project (2026 online edition), Tag 015M (citation not checked against the text);
Mathlib `NatTrans.rightDerived`; ported `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`. -/
def RightDerivedCompObjIsoInnerNaturality (F F' : C ⥤ D) (G : D ⥤ E) [F.Additive] [F'.Additive] [G.Additive]
    (β : F ≅ F') (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I))
    (hF'G : ∀ I : C, Injective I → G.rightAcyclic (F'.obj I)) (M : C) (hM : F.rightAcyclic M)
    (hM' : F'.rightAcyclic M) (n : ℕ) : Prop :=
  (NatTrans.rightDerived (Functor.whiskerRight β.hom G) n).app M ≫
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F' G hF'G M hM' n).hom =
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n).hom ≫
      (G.rightDerived n).map (β.hom.app M)

omit [EnoughInjectives D] in
/-- For `M` right acyclic for `F`, the unit of `RF` at `M[0]` is invertible (the first step of the ported
`LerayDegreewise.rightDerivedFunctorPlusSingleObjIso`).
Source: ported `Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso` (its first step); Mathlib
`Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc`, `Functor.rightDerived_fac_app`. -/
theorem isIso_rightDerivedFunctorPlusUnith_single (F : C ⥤ D) [F.Additive] (M : C) (hM : F.rightAcyclic M) :
    IsIso (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M)) := by
  have hM' : IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj M)) := hM
  have hφ := (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C))
    (HomotopyCategory.Plus.quasiIso C) F.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnith).1 inferInstance
  rw [← Functor.rightDerived_fac_app _
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C))
    (HomotopyCategory.Plus.quasiIso C) F.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnith ((HomotopyCategory.Plus.singleFunctor C 0).obj M)]
  infer_instance

omit [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives C]
  [EnoughInjectives D] in
/-- On bounded below homotopy categories, `F(M)[0] ≅ (F M)[0]` is natural in `F` (degreewise in degree `0` both
sides are `β_M` through the identifications `(single M)^0 ≅ M`).
Source: Mathlib `HomologicalComplex.singleMapHomologicalComplex`, `HomologicalComplex.to_single_hom_ext`; ported
`Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso`. -/
theorem mapHomotopyCategoryPlusSingleObjIso_naturality {F F' : C ⥤ D} [F.Additive] [F'.Additive] (β : F ⟶ F')
    (M : C) :
    (Functor.mapHomotopyCategoryPlusNatTrans β).app ((HomotopyCategory.Plus.singleFunctor C 0).obj M) ≫
        (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F' 0 M).hom =
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F 0 M).hom ≫
        (HomotopyCategory.Plus.singleFunctor D 0).map (β.app M) := by
  apply (HomotopyCategory.Plus.ι D).map_injective
  have hμ : ∀ (H : C ⥤ D) [H.Additive], (HomotopyCategory.Plus.ι D).map
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso H 0 M).hom =
        (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0).hom.app M) :=
    fun _ _ ↦ Functor.map_preimage _ _
  rw [Functor.map_comp, Functor.map_comp, hμ F, hμ F']
  change (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)) ≫ _ =
      _ ≫ (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).map (β.app M))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply HomologicalComplex.to_single_hom_ext
  simp [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, HomologicalComplex.single_map_f_self]

omit [EnoughInjectives D] in
/-- **`RF(M[0]) ≅ F(M)[0]` is natural in `F`.** For `β : F ⟶ F'` and `M` acyclic for both, `Rβ` at `M[0]` followed
by the isomorphism for `F'` is the isomorphism for `F` followed by `β_M[0]`.
Source: ported `Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso`,
`Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app`; `mapHomotopyCategoryPlusSingleObjIso_naturality`. -/
theorem rightDerivedFunctorPlusSingleObjIso_naturality {F F' : C ⥤ D} [F.Additive] [F'.Additive] (β : F ⟶ F')
    (M : C) (hM : F.rightAcyclic M) (hM' : F'.rightAcyclic M) :
    (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans β).app ((DerivedCategory.Plus.singleFunctor C 0).obj M) ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F' M hM').hom =
      (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom ≫
        (DerivedCategory.Plus.singleFunctor D 0).map (β.app M) := by
  have := isIso_rightDerivedFunctorPlusUnith_single F M hM
  have := isIso_rightDerivedFunctorPlusUnith_single F' M hM'
  have h₁ : F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M) ≫
      (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans β).app
        ((HomotopyCategory.Plus.singleFunctor C 0 ⋙ DerivedCategory.Plus.Qh).obj M) =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusNatTrans β).app ((HomotopyCategory.Plus.singleFunctor C 0).obj M)) ≫
        F'.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M) :=
    Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app β ((HomotopyCategory.Plus.singleFunctor C 0).obj M)
  have h₂ : ((Functor.singleFunctorPlusIsoCompQh (A := D) 0).app (F.obj M)).inv ≫
      (DerivedCategory.Plus.singleFunctor D 0).map (β.app M) =
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.singleFunctor D 0).map (β.app M)) ≫
        ((Functor.singleFunctorPlusIsoCompQh (A := D) 0).app (F'.obj M)).inv :=
    ((Functor.singleFunctorPlusIsoCompQh (A := D) 0).inv.naturality (β.app M)).symm
  have h₃ := mapHomotopyCategoryPlusSingleObjIso_naturality β M
  simp only [Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    asIso_inv, Category.assoc]
  rw [← (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans β).naturality_assoc, h₂]
  congr 1
  rw [IsIso.eq_inv_comp, ← Category.assoc, h₁, Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, h₃]

/-- **`RightDerivedCompObjIsoInnerNaturality` holds** for every isomorphism `β : F ≅ F'` and acyclicity data. Source:
ported `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`,
`Stacks.DerivedIndexing.rightDerivedIso_hom_naturality`; `rightDerivedFunctorPlusComp_naturality_left`,
`rightDerivedFunctorPlusSingleObjIso_naturality`; `ProperBaseChangeNaturality.trans_hom_naturality`,
`symm_hom_naturality`, `mapIso_hom_naturality`. -/
theorem rightDerivedCompObjIsoInnerNaturality_of_iso (F F' : C ⥤ D) (G : D ⥤ E) [F.Additive] [F'.Additive]
    [G.Additive] (β : F ≅ F') (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I))
    (hF'G : ∀ I : C, Injective I → G.rightAcyclic (F'.obj I)) (M : C) (hM : F.rightAcyclic M)
    (hM' : F'.rightAcyclic M) (n : ℕ) :
    RightDerivedCompObjIsoInnerNaturality F F' G β hFG hF'G M hM hM' n := by
  have h₁ := NatTrans.congr_app
    (Stacks.DerivedIndexing.rightDerivedIso_hom_naturality (Functor.whiskerRight β.hom G) n) M
  have h₂ := NatTrans.congr_app (rightDerivedFunctorPlusComp_naturality_left G β.hom)
    ((DerivedCategory.Plus.singleFunctor C 0).obj M)
  have h₃ := rightDerivedFunctorPlusSingleObjIso_naturality β.hom M hM hM'
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at h₁ h₂
  unfold RightDerivedCompObjIsoInnerNaturality Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso
  exact ProperBaseChangeNaturality.trans_hom_naturality h₁
    (ProperBaseChangeNaturality.trans_hom_naturality
      (ProperBaseChangeNaturality.mapIso_hom_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ)) h₂)
      (ProperBaseChangeNaturality.trans_hom_naturality
        (ProperBaseChangeNaturality.mapIso_hom_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ))
          (ProperBaseChangeNaturality.mapIso_hom_naturality G.rightDerivedFunctorPlus h₃))
        (ProperBaseChangeNaturality.symm_hom_naturality
          ((Stacks.DerivedIndexing.rightDerivedIso G n).hom.naturality (β.hom.app M)))))

end Inner

end HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedCompObjIsoCoherence
