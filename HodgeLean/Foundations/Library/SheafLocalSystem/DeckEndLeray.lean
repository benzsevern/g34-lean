module

public import HodgeLean.Foundations.Library.SheafLocalSystem.TubeFibreClasses
public import HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeDeck
public import HodgeLean.Foundations.Library.HigherDirectImage.IsotypicHomProofs
public import HodgeLean.Foundations.Library.HigherDirectImage.ModuleStructureDefs

@[expose] public section

/-!
# Deck endomorphisms through the Leray comparisons

Generic lemmas behind unit G3b-B of the compact `ParabolicFamily` hinge (`ActualDeckEndStalkAt`):
* the ported Leray comparison `R^n(G ∘ F)(M) ≅ R^nG(F M)` is natural in the inner functor `F`
  (`rightDerivedCompObjIso_hom_naturality_left`), through the comparison `R(G ∘ F) ⟶ RG ∘ RF`
  (`rightDerivedFunctorPlusComp_naturality_left`) and `RF(M[0]) ≅ F(M)[0]`
  (`rightDerivedFunctorPlusSingleObjIso_natTrans`);
* the exact-functor factor `G(R^pF M) ≅ R^p(G ∘ F)(M)` is natural in `G`
  (`rightDerivedCompObjIso_exact_naturality`);
* C7 `isotypicHomHigherDirectImageIso` is natural in the module `V`
  (`isotypicHomHigherDirectImageIso_hom_naturality`), and on `endModuleSheaf` precomposition with `r ↦ r x` is the
  endomorphism `ρ x` (`endModuleSheafIso_hom_toSpanSingleton`);
* C6 `higherDirectImage_comp_iso_of_acyclic` is associative (`higherDirectImage_comp_iso_of_acyclic_assoc`), so
  g3b1b's `deckEnd` for `p ≫ q` is C6-conjugate to `R^n q_*` of the deck endomorphism of `p_* M_X`
  (`deckEnd_comp_hom_comm`).
Scope: category theory only; no geometric input.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.SheafLocalSystem.DeckEndLeray

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section InnerNaturality

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]

/-- On bounded below homotopy categories, the transformation induced by `τ ▷ G` is `G` applied to the one induced by
`τ`, read through the identifications `(F ⋙ G)_* ≅ F_* ⋙ G_*` (degreewise both are `G(τ_{K^i})`).
Source: Mathlib `Functor.mapHomotopyCategoryPlusCompIso`, `Functor.mapHomologicalComplexCompIso`; ported
`Functor.mapHomotopyCategoryPlusNatTrans`; `TubeFibreClasses.mapHomotopyCategoryPlusNatTrans_whiskerLeft_comp`. -/
theorem mapHomotopyCategoryPlusNatTrans_whiskerRight_comp {F F' : C ⥤ D} [F.Additive] [F'.Additive]
    (τ : F ⟶ F') (G : D ⥤ E) [G.Additive] (K : HomotopyCategory.Plus C) :
    (Functor.mapHomotopyCategoryPlusNatTrans (Functor.whiskerRight τ G)).app K ≫
        (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F' ⋙ G))).inv.app K =
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K ≫
        G.mapHomotopyCategoryPlus.map ((Functor.mapHomotopyCategoryPlusNatTrans τ).app K) := by
  ext : 1
  obtain ⟨⟨K'⟩, _⟩ := K
  change (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Functor.whiskerRight τ G) (ComplexShape.up ℤ)).app K') ≫
      (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Iso.refl (F' ⋙ G)).inv (ComplexShape.up ℤ)).app K') =
    (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Iso.refl (F ⋙ G)).inv (ComplexShape.up ℤ)).app K') ≫
      (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K'))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext i
  simp

/-- On bounded below homotopy categories, `F(M)[0] ≅ (F M)[0]` is natural in `F`: for `τ : F ⟶ F'` the induced
transformation at `M[0]` followed by the identification for `F'` is the identification for `F` followed by `τ_M[0]`.
Source: Mathlib `HomologicalComplex.singleMapHomologicalComplex_hom_app_self`,
`HomologicalComplex.to_single_hom_ext`; ported `LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso`. -/
theorem mapHomotopyCategoryPlusSingleObjIso_natTrans {F F' : C ⥤ D} [F.Additive] [F'.Additive] (τ : F ⟶ F')
    (M : C) :
    (Functor.mapHomotopyCategoryPlusNatTrans τ).app ((HomotopyCategory.Plus.singleFunctor C 0).obj M) ≫
        (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F' 0 M).hom =
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F 0 M).hom ≫
        (HomotopyCategory.Plus.singleFunctor D 0).map (τ.app M) := by
  have hμ : ∀ (H : C ⥤ D) [H.Additive], (HomotopyCategory.Plus.ι D).map
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso H 0 M).hom =
        (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0).hom.app M) :=
    fun _ _ ↦ Functor.map_preimage _ _
  have hτ : (HomotopyCategory.Plus.ι D).map ((Functor.mapHomotopyCategoryPlusNatTrans τ).app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj M)) =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)) := rfl
  have hs : (HomotopyCategory.Plus.ι D).map ((HomotopyCategory.Plus.singleFunctor D 0).map (τ.app M)) =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).map (τ.app M)) := rfl
  have hchain : (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M) ≫
      (HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) 0).hom.app M =
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M ≫
        (HomologicalComplex.single D (ComplexShape.up ℤ) 0).map (τ.app M) := by
    refine HomologicalComplex.to_single_hom_ext ?_
    simp [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, HomologicalComplex.single_map_f_self]
  have h := congrArg (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map hchain
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  apply (HomotopyCategory.Plus.ι D).map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hτ, hs, hμ F, hμ F']
  exact h

variable [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives C]
  [EnoughInjectives D]

/-- **The canonical comparison `R(G ∘ F) ⟶ RG ∘ RF` is natural in `F`.** For `τ : F ⟶ F'`, the transformation of
right derived functors induced by `τ ▷ G`, followed by the comparison for `F'`, is the comparison for `F` followed by
`Rτ ▷ RG`. Source: The Stacks Project (2026 online edition), Tag 05T2 (the comparison transformation; citation not
checked against the text); ported `Functor.rightDerivedFunctorPlusComp_fac_app`,
`Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app`; Mathlib `Functor.rightDerived_ext`. -/
theorem rightDerivedFunctorPlusComp_naturality_left {F F' : C ⥤ D} [F.Additive] [F'.Additive] (τ : F ⟶ F')
    (G : D ⥤ E) [G.Additive] :
    Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans (Functor.whiskerRight τ G) ≫
        Functor.rightDerivedFunctorPlusComp F' G =
      Functor.rightDerivedFunctorPlusComp F G ≫
        Functor.whiskerRight (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans τ) G.rightDerivedFunctorPlus := by
  refine Functor.rightDerived_ext (F ⋙ G).rightDerivedFunctorPlus (F ⋙ G).rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso C) _ _ _ ?_
  ext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  have hn := G.rightDerivedFunctorPlusUnith.naturality ((Functor.mapHomotopyCategoryPlusNatTrans τ).app K)
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app (Functor.whiskerRight τ G) K),
    Functor.rightDerivedFunctorPlusComp_fac_app F' G K,
    reassoc_of% (Functor.rightDerivedFunctorPlusComp_fac_app F G K),
    ← Functor.map_comp G.rightDerivedFunctorPlus (F.rightDerivedFunctorPlusUnith.app K),
    Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app τ K, Functor.map_comp, ← reassoc_of% hn,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, mapHomotopyCategoryPlusNatTrans_whiskerRight_comp]

omit [EnoughInjectives D] in
/-- **`RF(M[0]) ≅ F(M)[0]` is natural in `F`.** For `τ : F ⟶ F'` and `M` acyclic for both, `Rτ` at `M[0]` followed by
the isomorphism for `F'` is the isomorphism for `F` followed by `τ_M[0]`.
Source: ported `LerayDegreewise.rightDerivedFunctorPlusSingleObjIso`, `rightDerivedFunctorPlusNatTrans_app`;
`TubeFibreClasses.rightDerivedFunctorPlusSingleObjIso_unit`; `mapHomotopyCategoryPlusSingleObjIso_natTrans`. -/
theorem rightDerivedFunctorPlusSingleObjIso_natTrans {F F' : C ⥤ D} [F.Additive] [F'.Additive] (τ : F ⟶ F')
    (M : C) (hM : F.rightAcyclic M) (hM' : F'.rightAcyclic M) :
    (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans τ).app ((DerivedCategory.Plus.singleFunctor C 0).obj M) ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F' M hM').hom =
      (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom ≫
        (DerivedCategory.Plus.singleFunctor D 0).map (τ.app M) := by
  have hF := TubeFibreClasses.rightDerivedFunctorPlusSingleObjIso_unit F M hM
  have hF' := TubeFibreClasses.rightDerivedFunctorPlusSingleObjIso_unit F' M hM'
  have : IsIso (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M)) := by
    have : IsIso (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M) ≫
        F.rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom) := by
      rw [hF]; infer_instance
    exact IsIso.of_isIso_comp_right _
      (F.rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom)
  have hs := (Functor.singleFunctorPlusIsoCompQh (A := D) 0).inv.naturality (τ.app M)
  simp only [Functor.comp_map] at hs
  have hn : F.rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv ≫
      (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans τ).app ((DerivedCategory.Plus.singleFunctor C 0).obj M) =
      (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans τ).app
          (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.singleFunctor C 0).obj M)) ≫
        F'.rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv :=
    (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans τ).naturality _
  rw [← cancel_epi (F.rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv),
    ← cancel_epi (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M)),
    reassoc_of% hF, reassoc_of% hn,
    reassoc_of% (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app τ
      ((HomotopyCategory.Plus.singleFunctor C 0).obj M)), hF']
  simp only [Iso.app_inv]
  rw [← hs, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, mapHomotopyCategoryPlusSingleObjIso_natTrans]

/-- **The ported Leray comparison is natural in the inner functor.** For `τ : F ⟶ F'`, `R^n(τ ▷ G)` followed by
`rightDerivedCompObjIso F' G` is `rightDerivedCompObjIso F G` followed by `R^nG(τ_M)`. Source: The Stacks Project
(2026 online edition), Tag 015M (citation not checked against the text); ported
`Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`, `Stacks.DerivedIndexing.rightDerivedIso_hom_naturality`;
`rightDerivedFunctorPlusComp_naturality_left`, `rightDerivedFunctorPlusSingleObjIso_natTrans`;
`ProperBaseChangeNaturality.trans_hom_naturality`. -/
theorem rightDerivedCompObjIso_hom_naturality_left {F F' : C ⥤ D} [F.Additive] [F'.Additive] (τ : F ⟶ F')
    (G : D ⥤ E) [G.Additive] (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I))
    (hF'G : ∀ I : C, Injective I → G.rightAcyclic (F'.obj I)) (M : C) (hM : F.rightAcyclic M)
    (hM' : F'.rightAcyclic M) (n : ℕ) :
    (NatTrans.rightDerived (Functor.whiskerRight τ G) n).app M ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F' G hF'G M hM' n).hom =
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n).hom ≫
        (G.rightDerived n).map (τ.app M) := by
  have h₁ := NatTrans.congr_app
    (Stacks.DerivedIndexing.rightDerivedIso_hom_naturality (Functor.whiskerRight τ G) n) M
  have h₄ := (Stacks.DerivedIndexing.rightDerivedIso G n).hom.naturality (τ.app M)
  have h₂ := NatTrans.congr_app (rightDerivedFunctorPlusComp_naturality_left τ G)
    ((DerivedCategory.Plus.singleFunctor C 0).obj M)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at h₁ h₂
  unfold Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso
  exact ProperBaseChangeNaturality.trans_hom_naturality h₁
    (ProperBaseChangeNaturality.trans_hom_naturality
      (ProperBaseChangeNaturality.mapIso_hom_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ)) h₂)
      (ProperBaseChangeNaturality.trans_hom_naturality
        (ProperBaseChangeNaturality.mapIso_hom_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ))
          (ProperBaseChangeNaturality.mapIso_hom_naturality G.rightDerivedFunctorPlus
            (rightDerivedFunctorPlusSingleObjIso_natTrans τ M hM hM')))
        (ProperBaseChangeNaturality.symm_hom_naturality h₄)))

end InnerNaturality

section ExactFactor

attribute [local semireducible] HomotopyCategory.homologyFunctor

/-- `(a ≫ b ≫ e) ≫ e⁻¹ = a ≫ b`.
Source: Mathlib `CategoryTheory.Iso.hom_inv_id`, `CategoryTheory.Category.assoc`. -/
theorem comp_comp_hom_inv_id {𝒞 : Type*} [Category* 𝒞] {X Y Z W : 𝒞} (a : X ⟶ Y) (b : Y ⟶ Z) (e : Z ≅ W) :
    (a ≫ b ≫ e.hom) ≫ e.inv = a ≫ b := by
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The exact-functor factor is natural.** For exact `G, G'` and `τ : G ⟶ G'`, the port's
`G(R^pF M) ≅ R^p(G ∘ F)(M)` intertwines `τ` at `R^pF M` with `R^p(F ◁ τ)` at `M` (both are `τ` on the homology of
`F` applied to the injective resolution of `M`).
Source: Mathlib `NatTrans.app_homology`, `ShortComplex.mapHomologyIso`; ported
`Stacks.Cohomology.ProperBaseChange.rightDerivedCompObjIso`. -/
theorem rightDerivedCompObjIso_exact_naturality {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C] [HasInjectiveResolutions A] (F : A ⥤ B) [F.Additive] {G G' : B ⥤ C}
    [G.Additive] [G'.Additive] [G.PreservesHomology] [G'.PreservesHomology] (τ : G ⟶ G') (M : A) (p : ℕ) :
    τ.app ((F.rightDerived p).obj M) ≫ (Stacks.Cohomology.ProperBaseChange.rightDerivedCompObjIso F G' M p).hom =
      (Stacks.Cohomology.ProperBaseChange.rightDerivedCompObjIso F G M p).hom ≫
        (NatTrans.rightDerived (Functor.whiskerLeft F τ) p).app M := by
  have h := NatTrans.app_homology τ
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((injectiveResolutions A).obj M).as).sc p)
  have d1 : ∀ (H : B ⥤ C) [H.Additive] [H.PreservesHomology],
      (Stacks.Cohomology.ProperBaseChange.rightDerivedCompObjIso F H M p).hom =
        ((((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((injectiveResolutions A).obj M).as).sc p).mapHomologyIso H).inv := fun _ _ _ ↦ rfl
  have d2 : (NatTrans.rightDerived (Functor.whiskerLeft F τ) p).app M =
      ShortComplex.homologyMap ((((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((injectiveResolutions A).obj M).as).sc p).mapNatTrans τ) := rfl
  rw [d1 G, d1 G', d2]
  exact (congrArg (· ≫ _) h).trans (comp_comp_hom_inv_id _ _ _)

end ExactFactor

section CompositeShape

/-- **The shape of C7 is natural.** For an additive `P`, exact `Gy, Gy'`, additive `Gx, Gx'`, `Q`, identifications
`P ⋙ Gy ≅ Gx ⋙ Q`, `P ⋙ Gy' ≅ Gx' ⋙ Q` and transformations `βY : Gy ⟶ Gy'`, `βX : Gx ⟶ Gx'` compatible with them,
the composite `Gy(R^nP M) ≅ R^n(P ⋙ Gy)(M) ≅ R^n(Gx ⋙ Q)(M) ≅ R^nQ(Gx M)` intertwines `βY` with `R^nQ(βX)`.
Source: `rightDerivedCompObjIso_exact_naturality`, `rightDerivedCompObjIso_hom_naturality_left`; Mathlib
`NatTrans.rightDerived_comp`. -/
theorem compositeIso_hom_naturality {C D E ℬ : Type*} [Category* C] [Category* D] [Category* E] [Category* ℬ]
    [Abelian C] [Abelian D] [Abelian E] [Abelian ℬ] [HasDerivedCategory C] [HasDerivedCategory D]
    [HasDerivedCategory E] [EnoughInjectives C] [EnoughInjectives D] (P : C ⥤ ℬ) [P.Additive]
    {Gy Gy' : ℬ ⥤ E} [Gy.Additive] [Gy'.Additive] [Gy.PreservesHomology] [Gy'.PreservesHomology]
    {Gx Gx' : C ⥤ D} [Gx.Additive] [Gx'.Additive] (Q : D ⥤ E) [Q.Additive]
    (aux : P ⋙ Gy ≅ Gx ⋙ Q) (aux' : P ⋙ Gy' ≅ Gx' ⋙ Q) (βY : Gy ⟶ Gy') (βX : Gx ⟶ Gx')
    (hw : Functor.whiskerLeft P βY ≫ aux'.hom = aux.hom ≫ Functor.whiskerRight βX Q)
    (hFG : ∀ I : C, Injective I → Q.rightAcyclic (Gx.obj I))
    (hF'G : ∀ I : C, Injective I → Q.rightAcyclic (Gx'.obj I)) (M : C) (hM : Gx.rightAcyclic M)
    (hM' : Gx'.rightAcyclic M) (n : ℕ) :
    βY.app ((P.rightDerived n).obj M) ≫
        (Stacks.Cohomology.ProperBaseChange.rightDerivedCompObjIso P Gy' M n ≪≫
          (Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso aux' n).app M ≪≫
          Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso Gx' Q hF'G M hM' n).hom =
      (Stacks.Cohomology.ProperBaseChange.rightDerivedCompObjIso P Gy M n ≪≫
          (Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso aux n).app M ≪≫
          Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso Gx Q hFG M hM n).hom ≫
        (Q.rightDerived n).map (βX.app M) := by
  have h2 := NatTrans.congr_app ((NatTrans.rightDerived_comp _ _ n).symm.trans
    ((congrArg (NatTrans.rightDerived · n) hw).trans (NatTrans.rightDerived_comp _ _ n))) M
  simp only [NatTrans.comp_app] at h2
  exact ProperBaseChangeNaturality.trans_hom_naturality (rightDerivedCompObjIso_exact_naturality P βY M n)
    (ProperBaseChangeNaturality.trans_hom_naturality h2
      (rightDerivedCompObjIso_hom_naturality_left βX Q hFG hF'G M hM hM' n))

end CompositeShape

section Isotypic

universe u

/-- `Hom_R(V, –)` commutes with `f_*` (`isotypicHom_pushforward_aux`, the identity) compatibly with precomposition by
`φ : V' ⟶ V` on both sides.
Source: `HigherDirectImage.isotypicHom_pushforward_aux`; Mathlib `sheafCompose_map`, `preadditiveCoyoneda`. -/
theorem isotypicHom_pushforward_whisker {X Y : TopCat.{u}} (f : X ⟶ Y) (R : Type u) [Ring R]
    {V V' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
    (φ : ModuleCat.of R V' ⟶ ModuleCat.of R V) :
    Functor.whiskerLeft (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f)
        (sheafCompose_map (Opens.grothendieckTopology Y) (preadditiveCoyoneda.map φ.op)) ≫
        (HigherDirectImage.isotypicHom_pushforward_aux f R V').hom =
      (HigherDirectImage.isotypicHom_pushforward_aux f R V).hom ≫
        Functor.whiskerRight (sheafCompose_map (Opens.grothendieckTopology X) (preadditiveCoyoneda.map φ.op))
          (Stacks.Topology.pushforwardSheafFunctor f) := by
  refine NatTrans.ext (funext fun G ↦ ?_)
  simp only [HigherDirectImage.isotypicHom_pushforward_aux, Iso.refl_hom]
  rfl

/-- **C7 is natural in the module.** For `φ : V' ⟶ V`, precomposition with `φ` on `Hom_R(V, R^q f_* F)` followed by
C7 for `V'` is C7 for `V` followed by `R^q f_*` of precomposition with `φ` on `Hom_R(V, F)`.
Source: The Stacks Project (2026 online edition), Tag 015M (citation not checked against the text); C7
`HigherDirectImage.isotypicHomHigherDirectImageIso`; `rightDerivedCompObjIso_exact_naturality`,
`compositeIso_hom_naturality`, `isotypicHom_pushforward_whisker`. -/
theorem isotypicHomHigherDirectImageIso_hom_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (R : Type u) [Ring R]
    {V V' : Type u} [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Projective R V]
    [AddCommGroup V'] [Module R V'] [Module.Finite R V'] [Module.Projective R V']
    (φ : ModuleCat.of R V' ⟶ ModuleCat.of R V) (F : TopCat.Sheaf (ModuleCat.{u} R) X) (q : ℕ) :
    (sheafCompose_map (Opens.grothendieckTopology Y) (preadditiveCoyoneda.map φ.op)).app
        (((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).rightDerived q).obj F) ≫
        (HigherDirectImage.isotypicHomHigherDirectImageIso f R V' F q).hom =
      (HigherDirectImage.isotypicHomHigherDirectImageIso f R V F q).hom ≫
        ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).map
          ((sheafCompose_map (Opens.grothendieckTopology X) (preadditiveCoyoneda.map φ.op)).app F) := by
  have : PreservesFiniteLimits (HigherDirectImage.isotypicHomSheaf R V X) :=
    have := HigherDirectImage.isotypicHomSheaf_preservesHomology_aux R V X
    (HigherDirectImage.isotypicHomSheaf R V X).preservesFiniteLimits_of_preservesHomology
  have : PreservesFiniteColimits (HigherDirectImage.isotypicHomSheaf R V X) :=
    have := HigherDirectImage.isotypicHomSheaf_preservesHomology_aux R V X
    (HigherDirectImage.isotypicHomSheaf R V X).preservesFiniteColimits_of_preservesHomology
  have : PreservesFiniteLimits (HigherDirectImage.isotypicHomSheaf R V' X) :=
    have := HigherDirectImage.isotypicHomSheaf_preservesHomology_aux R V' X
    (HigherDirectImage.isotypicHomSheaf R V' X).preservesFiniteLimits_of_preservesHomology
  have : PreservesFiniteColimits (HigherDirectImage.isotypicHomSheaf R V' X) :=
    have := HigherDirectImage.isotypicHomSheaf_preservesHomology_aux R V' X
    (HigherDirectImage.isotypicHomSheaf R V' X).preservesFiniteColimits_of_preservesHomology
  have hFG : ∀ I : TopCat.Sheaf (ModuleCat.{u} R) X, Injective I →
      (Stacks.Topology.pushforwardSheafFunctor f).rightAcyclic
        ((HigherDirectImage.isotypicHomSheaf R V X).obj I) := fun I _ =>
    (Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ _).2
      (fun p hp => HigherDirectImage.isotypicHomSheaf_isZero_higherDirectImage_aux f R V I p hp)
  have hF'G : ∀ I : TopCat.Sheaf (ModuleCat.{u} R) X, Injective I →
      (Stacks.Topology.pushforwardSheafFunctor f).rightAcyclic
        ((HigherDirectImage.isotypicHomSheaf R V' X).obj I) := fun I _ =>
    (Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ _).2
      (fun p hp => HigherDirectImage.isotypicHomSheaf_isZero_higherDirectImage_aux f R V' I p hp)
  have := HigherDirectImage.isotypicHomSheaf_preservesHomology_aux R V Y
  have := HigherDirectImage.isotypicHomSheaf_preservesHomology_aux R V' Y
  unfold HigherDirectImage.isotypicHomHigherDirectImageIso
  exact compositeIso_hom_naturality (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f)
    (Stacks.Topology.pushforwardSheafFunctor f) (HigherDirectImage.isotypicHom_pushforward_aux f R V)
    (HigherDirectImage.isotypicHom_pushforward_aux f R V')
    (sheafCompose_map (Opens.grothendieckTopology Y) (preadditiveCoyoneda.map φ.op))
    (sheafCompose_map (Opens.grothendieckTopology X) (preadditiveCoyoneda.map φ.op))
    (isotypicHom_pushforward_whisker f R φ) hFG hF'G F
    ((HigherDirectImage.isotypicHomSheaf R V X).rightAcyclic_of_exact F)
    ((HigherDirectImage.isotypicHomSheaf R V' X).rightAcyclic_of_exact F) q

/-- **On `endModuleSheaf`, precomposition with `r ↦ r x` is `ρ x`.** Under `Hom_R(R, endModuleSheaf R A ρ) ≅ A`
(evaluation at `1`), precomposition with right multiplication by `x` on `R` is the endomorphism `ρ x` of `A`
(`φ(x) = φ(x • 1) = x • φ(1)`).
Source: `HigherDirectImage.endModuleSheafIso`, `HigherDirectImage.sectionModule`; Mathlib
`LinearMap.toSpanSingleton_apply`, `map_smul`. -/
theorem endModuleSheafIso_hom_toSpanSingleton {Y : TopCat.{0}} (R : Type) [Ring R]
    (A : TopCat.Sheaf AddCommGrpCat.{0} Y) (ρ : R →+* End A) (x : R) :
    (sheafCompose_map (Opens.grothendieckTopology Y)
        (preadditiveCoyoneda.map (ModuleCat.ofHom (LinearMap.toSpanSingleton R R x)).op)).app
          (HigherDirectImage.endModuleSheaf R A ρ) ≫
        (HigherDirectImage.endModuleSheafIso R A ρ).hom =
      (HigherDirectImage.endModuleSheafIso R A ρ).hom ≫ (ρ x).asHom := by
  apply ObjectProperty.hom_ext
  ext U φ
  have hφ : φ.hom x = x • φ.hom 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  change φ.hom ((1 : R) • x) = (ρ x).asHom.hom.app U (φ.hom 1)
  rw [one_smul, hφ]
  rfl

end Isotypic

section DeckComposite

variable {X Y Z W : TopCat.{0}}

set_option quotPrecheck false in
/-- The constant sheaf functor on a topological space. -/
local notation "c(" X ")" => constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

/-- C6 is the ported Leray comparison: its first factor `R^q` of the identity `(f ≫ g)_* = f_* ⋙ g_*` is the
identity.
Source: C6 `HigherDirectImage.higherDirectImage_comp_iso_of_acyclic`; Mathlib `NatTrans.rightDerived_id`. -/
theorem higherDirectImage_comp_iso_of_acyclic_hom_eq (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (hF : ∀ q : ℕ, 0 < q → IsZero (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj F)) (q : ℕ) :
    (HigherDirectImage.higherDirectImage_comp_iso_of_acyclic f g F hF q).hom =
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso
        (Stacks.Topology.pushforwardSheafFunctor f) (Stacks.Topology.pushforwardSheafFunctor g)
        (fun I hI ↦ HigherDirectImage.rightAcyclic_pushforward_of_injective f g I hI) F
        ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ F).2 hF) q).hom := by
  have h := NatTrans.congr_app (NatTrans.rightDerived_id (Stacks.Topology.pushforwardSheafFunctor (f ≫ g)) q) F
  unfold HigherDirectImage.higherDirectImage_comp_iso_of_acyclic
  exact (congrArg (· ≫ _) h).trans (Category.id_comp _)

/-- **C6 is associative.** For `e : X ⟶ Y`, `p : Y ⟶ Z`, `q : Z ⟶ W` and the acyclicity hypotheses, C6 for
`(e, p ≫ q)` followed by C6 for `(p, q)` at `e_* F` is C6 for `(e ≫ p, q)`.
Source: `TubeFibreClasses.rightDerivedCompObjIso_hom_assoc`; `higherDirectImage_comp_iso_of_acyclic_hom_eq`. -/
theorem higherDirectImage_comp_iso_of_acyclic_assoc (e : X ⟶ Y) (p : Y ⟶ Z) (q : Z ⟶ W)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (he : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor e).rightDerived i).obj F))
    (hp : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor p).rightDerived i).obj
      ((Stacks.Topology.pushforwardSheafFunctor e).obj F)))
    (hep : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor (e ≫ p)).rightDerived i).obj F))
    (n : ℕ) :
    (HigherDirectImage.higherDirectImage_comp_iso_of_acyclic e (p ≫ q) F he n).hom ≫
        (HigherDirectImage.higherDirectImage_comp_iso_of_acyclic p q
          ((Stacks.Topology.pushforwardSheafFunctor e).obj F) hp n).hom =
      (HigherDirectImage.higherDirectImage_comp_iso_of_acyclic (e ≫ p) q F hep n).hom := by
  rw [higherDirectImage_comp_iso_of_acyclic_hom_eq, higherDirectImage_comp_iso_of_acyclic_hom_eq,
    higherDirectImage_comp_iso_of_acyclic_hom_eq]
  exact (TubeFibreClasses.rightDerivedCompObjIso_hom_assoc (Stacks.Topology.pushforwardSheafFunctor e)
    (Stacks.Topology.pushforwardSheafFunctor p) (Stacks.Topology.pushforwardSheafFunctor q)
    (fun I hI ↦ HigherDirectImage.rightAcyclic_pushforward_of_injective e (p ≫ q) I hI)
    (fun I hI ↦ HigherDirectImage.rightAcyclic_pushforward_of_injective p q I hI)
    (fun I hI ↦ HigherDirectImage.rightAcyclic_pushforward_of_injective (e ≫ p) q I hI) F
    ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ F).2 he)
    ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ _).2 hp)
    ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ F).2 hep) n).symm

/-- C6 transported along an equality `p' = p` of the first map.
Source: C6 `HigherDirectImage.higherDirectImage_comp_iso_of_acyclic`; Mathlib `eqToHom_refl`. -/
theorem higherDirectImage_comp_iso_of_acyclic_congr {p p' : Y ⟶ Z} (q : Z ⟶ W) (h : p' = p)
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
    (hp' : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor p').rightDerived i).obj F))
    (hp : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor p).rightDerived i).obj F)) (n : ℕ) :
    (HigherDirectImage.higherDirectImage_comp_iso_of_acyclic p' q F hp' n).hom ≫
        ((Stacks.Topology.pushforwardSheafFunctor q).rightDerived n).map
          (eqToHom (congrArg (fun φ ↦ (Stacks.Topology.pushforwardSheafFunctor φ).obj F) h)) =
      eqToHom (congrArg (fun φ ↦ ((Stacks.Topology.pushforwardSheafFunctor (φ ≫ q)).rightDerived n).obj F) h) ≫
        (HigherDirectImage.higherDirectImage_comp_iso_of_acyclic p q F hp n).hom := by
  subst h
  simp

/-- g3b1b's `deckComparison` for `p ≫ q`, followed by C6 for `(p, q)`, is C6 for `(p, q)` at `d_* M_X` followed by
`R^n q_*` of the identification `p_* d_* M_X = p_* M_X` (`d ≫ p = p`).
Source: `ProperBaseChangeDeck.deckComparison`; `higherDirectImage_comp_iso_of_acyclic_assoc`,
`higherDirectImage_comp_iso_of_acyclic_congr`. -/
theorem deckComparison_comp_hom (p : X ⟶ Y) (q : Y ⟶ Z) (d : X ≅ X) (hd : d.hom ≫ p = p)
    (hdq : d.hom ≫ p ≫ q = p ≫ q) (M : AddCommGrpCat.{0})
    (hacyc : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived i).obj
      (c(X).obj M)))
    (hp : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor p).rightDerived i).obj (c(X).obj M)))
    (hp' : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor p).rightDerived i).obj
      ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj (c(X).obj M))))
    (hdp : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor (d.hom ≫ p)).rightDerived i).obj
      (c(X).obj M)))
    (n : ℕ) :
    ProperBaseChangeDeck.deckComparison (p ≫ q) d hdq M hacyc n ≫
        (HigherDirectImage.higherDirectImage_comp_iso_of_acyclic p q (c(X).obj M) hp n).hom =
      (HigherDirectImage.higherDirectImage_comp_iso_of_acyclic p q
          ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj (c(X).obj M)) hp' n).hom ≫
        ((Stacks.Topology.pushforwardSheafFunctor q).rightDerived n).map
          (eqToHom (show (Stacks.Topology.pushforwardSheafFunctor p).obj
              ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj (c(X).obj M)) =
            (Stacks.Topology.pushforwardSheafFunctor p).obj (c(X).obj M) from
              congrArg (fun φ ↦ (Stacks.Topology.pushforwardSheafFunctor φ).obj (c(X).obj M)) hd)) := by
  unfold ProperBaseChangeDeck.deckComparison
  rw [Category.assoc, Iso.inv_comp_eq,
    reassoc_of% (higherDirectImage_comp_iso_of_acyclic_assoc d.hom p q (c(X).obj M) hacyc hp' hdp n)]
  exact (higherDirectImage_comp_iso_of_acyclic_congr q hd (c(X).obj M) hdp hp n).symm

/-- **g3b1b's `deckEnd` for `p ≫ q` is C6-conjugate to the deck endomorphism of `p_* M_X`.** For a homeomorphism `d`
of `X` over `p` and `p_* M_X` with vanishing higher direct images, `deckEnd (p ≫ q) d` followed by C6 for `(p, q)` is
C6 followed by `R^n q_*` of `pushforwardConstEnd p d`. Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma
`lem:gm`, proof, TeX l.472 (the Leray step `R¹a_*K = R¹π̄_*(p_*K)` for `a = π̄ ∘ p`, here compatible with a self-map
over `p`; checked against source); `ProperBaseChangeDeck.deckEnd`; `deckComparison_comp_hom`;
`ProperBaseChangeNaturality.higherDirectImage_comp_iso_of_acyclic_hom_naturality`. -/
theorem deckEnd_comp_hom_comm (p : X ⟶ Y) (q : Y ⟶ Z) (d : X ≅ X) (hd : d.hom ≫ p = p)
    (hdq : d.hom ≫ p ≫ q = p ≫ q) (M : AddCommGrpCat.{0})
    (hacyc : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived i).obj
      (c(X).obj M)))
    (hp : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor p).rightDerived i).obj (c(X).obj M)))
    (n : ℕ) :
    ProperBaseChangeDeck.deckEnd (p ≫ q) d hdq M hacyc n ≫
        (HigherDirectImage.higherDirectImage_comp_iso_of_acyclic p q (c(X).obj M) hp n).hom =
      (HigherDirectImage.higherDirectImage_comp_iso_of_acyclic p q (c(X).obj M) hp n).hom ≫
        ((Stacks.Topology.pushforwardSheafFunctor q).rightDerived n).map
          (HigherDirectImage.pushforwardConstEnd p d.hom hd M).asHom := by
  have hdp : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor (d.hom ≫ p)).rightDerived i).obj
      (c(X).obj M)) := fun i hi ↦ by rw [hd]; exact hp i hi
  have hp' : ∀ i : ℕ, 0 < i → IsZero (((Stacks.Topology.pushforwardSheafFunctor p).rightDerived i).obj
      ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj (c(X).obj M))) := fun i hi ↦
    (hdp i hi).of_iso (HigherDirectImage.higherDirectImage_comp_iso_of_acyclic d.hom p (c(X).obj M) hacyc i).symm
  unfold ProperBaseChangeDeck.deckEnd
  rw [Category.assoc, deckComparison_comp_hom p q d hd hdq M hacyc hp hp' hdp n,
    reassoc_of% (ProperBaseChangeNaturality.higherDirectImage_comp_iso_of_acyclic_hom_naturality p q
      (HigherDirectImage.constantPushforwardMap d.hom M) hp hp' n),
    ← Functor.map_comp]
  rfl

end DeckComposite

section Conjugation

/-- Conjugating a square through a functor: if `β ≫ c = c ≫ Φ βX`, `βX ≫ u = u ≫ ρ` and `E ≫ e = e ≫ Φ ρ`, then
`β` and `E` are intertwined by `c ≫ Φ u ≫ e⁻¹`.
Source: Mathlib `CategoryTheory.Functor.map_comp`, `CategoryTheory.Iso.comp_inv_eq`. -/
theorem conj_chain {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (Φ : 𝒞 ⥤ 𝒟) {A W : 𝒟} {X₀ Y₀ : 𝒞}
    {β : A ⟶ A} {c : A ⟶ Φ.obj X₀} {βX : X₀ ⟶ X₀} {u : X₀ ⟶ Y₀} {ρ : Y₀ ⟶ Y₀} {e : W ≅ Φ.obj Y₀}
    {E : W ⟶ W} (h1 : β ≫ c = c ≫ Φ.map βX) (h2 : βX ≫ u = u ≫ ρ) (h3 : E ≫ e.hom = e.hom ≫ Φ.map ρ) :
    β ≫ c ≫ Φ.map u ≫ e.inv = (c ≫ Φ.map u ≫ e.inv) ≫ E := by
  have h3' : Φ.map ρ ≫ e.inv = e.inv ≫ E := by
    rw [Iso.comp_inv_eq, Category.assoc, h3, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h1, ← Φ.map_comp_assoc, h2, Φ.map_comp_assoc, h3']
  simp only [Category.assoc]

end Conjugation

end HodgeLean.Foundations.Library.SheafLocalSystem.DeckEndLeray
