module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFibreDerived
public import HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeNaturality

@[expose] public section

/-!
# The ported Leray comparison is natural in the outer functor (track F-PBC, input of `TubeFibreClasses`)

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the stalk of `R¹a_*K` is the cohomology of the fibre; proper base change
for the family of curves is taken as standard there). `ParabolicFibreDerived.RightDerivedCompObjIsoHomNaturality`;
`ProperBaseChangeNaturality.rightDerivedCompObjIso_hom_naturality` (the same comparison, natural in the object); The
Stacks Project (2026 online edition), Tag 05T2 (the comparison `R(G ∘ F) ⟶ RG ∘ RF`) and Tag 015M (it is invertible
under acyclicity; neither citation checked against the text).

The ported comparison `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n :
R^n(G ∘ F)(M) ≅ R^nG(F M)` is a composite of four isomorphisms: the comparison of Mathlib's `ℕ`-indexed derived
functors with the bounded below derived category (`Stacks.DerivedIndexing.rightDerivedIso`), the canonical map
`Functor.rightDerivedFunctorPlusComp F G : R(G ∘ F) ⟶ RG ∘ RF`, `RG` applied to `RF(M[0]) ≅ F(M)[0]`, and the inverse of
the first comparison for `G`. A companion file has the naturality in `M`. This file has the naturality in `G`:

* `mapHomotopyCategoryPlusNatTrans_whiskerLeft_comp`: on bounded below homotopy categories, `F ◁ τ` and `τ` at `F K`
  agree through the identification of the functor induced by `G ∘ F` with the composite (chain-level identity);
* `rightDerivedFunctorPlusComp_naturality_right`: the canonical map `R(G ∘ F) ⟶ RG ∘ RF` is natural in `G`, for the
  transformations of right derived functors induced by `F ◁ τ` and by `τ` (both sides are determined by their
  composites with the unit of `R(G ∘ F)`);
* `rightDerivedCompObjIsoHomNaturality`: the statement `ParabolicFibreDerived.RightDerivedCompObjIsoHomNaturality F`,
  for every additive `F`.

The associativity companion of step 3 of the fpbc2 route (for `F₁ : C ⥤ D₁`, `F₂ : D₁ ⥤ D₂`, `G : D₂ ⥤ E`):

* `mapHomotopyCategoryPlusCompIso_inv_assoc`, `mapHomotopyCategoryPlusSingleObjIso_comp`: chain-level identities on
  bounded below homotopy categories (the second through the faithful inclusion, since the ported
  `mapHomotopyCategoryPlusSingleObjIso` is a `Functor.preimageIso`);
* `rightDerivedFunctorPlusComp_assoc`: the canonical maps `R(G ∘ F) ⟶ RG ∘ RF` are associative;
* `rightDerivedFunctorPlusSingleObjIso_unit`, `rightDerivedFunctorPlusSingleObjIso_comp`: `RF(M[0]) ≅ F(M)[0]` against
  the unit, and its compatibility with composition;
* `rightDerivedCompObjIso_hom_eq` (the ported comparison written out) and `rightDerivedCompObjIso_hom_assoc`: the
  comparison through `F₁ ⋙ F₂` is the comparison through `F₁` followed by the one through `F₂`.

The remaining input, stated once: `TubePullbackSection P a` (one map from the model fibre's `R¹Γ` to the tube's derived
sections split by every fibre restriction), with `tubeFibreClasses_of_tubePullbackSection` and
`locallyConstantOnChartsDerived_of_tubePullbackSection` (units F-PBC-2/3 from it).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.SheafLocalSystem.TubeFibreClasses

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Comparison

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives C] [EnoughInjectives D]

omit [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives C]
  [EnoughInjectives D] in
/-- On bounded below homotopy categories, the transformation induced by `F ◁ τ` is the one induced by `τ` at `F K`,
read through the identification `(F ⋙ G)_* ≅ F_* ⋙ G_*` of the induced functors (degreewise both are
`τ_{F(K^i)}`).
Source: Mathlib `Functor.mapHomotopyCategoryPlusCompIso`, `Functor.mapHomologicalComplexCompIso`; ported
`Functor.mapHomotopyCategoryPlusNatTrans`. -/
theorem mapHomotopyCategoryPlusNatTrans_whiskerLeft_comp (F : C ⥤ D) [F.Additive] {G G' : D ⥤ E}
    [G.Additive] [G'.Additive] (τ : G ⟶ G') (K : HomotopyCategory.Plus C) :
    (Functor.mapHomotopyCategoryPlusNatTrans (Functor.whiskerLeft F τ)).app K ≫
        (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G'))).inv.app K =
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K ≫
        (Functor.mapHomotopyCategoryPlusNatTrans τ).app (F.mapHomotopyCategoryPlus.obj K) := by
  ext : 1
  obtain ⟨⟨K'⟩, _⟩ := K
  change (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Functor.whiskerLeft F τ) (ComplexShape.up ℤ)).app K') ≫
      (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Iso.refl (F ⋙ G')).inv (ComplexShape.up ℤ)).app K') =
    (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Iso.refl (F ⋙ G)).inv (ComplexShape.up ℤ)).app K') ≫
      (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K'))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext i
  simp

/-- **The canonical comparison `R(G ∘ F) ⟶ RG ∘ RF` is natural in `G`.** For `τ : G ⟶ G'`, the transformation of
right derived functors induced by `F ◁ τ`, followed by the comparison for `G'`, is the comparison for `G` followed by
`RF ◁ Rτ`. Source: The Stacks Project (2026 online edition), Tag 05T2 (the comparison transformation; citation not
checked against the text); ported `Functor.rightDerivedFunctorPlusComp_fac_app`,
`Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app`; Mathlib `Functor.rightDerived_ext`. -/
theorem rightDerivedFunctorPlusComp_naturality_right (F : C ⥤ D) [F.Additive] {G G' : D ⥤ E}
    [G.Additive] [G'.Additive] (τ : G ⟶ G') :
    Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans (Functor.whiskerLeft F τ) ≫
        Functor.rightDerivedFunctorPlusComp F G' =
      Functor.rightDerivedFunctorPlusComp F G ≫
        Functor.whiskerLeft F.rightDerivedFunctorPlus (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans τ) := by
  refine Functor.rightDerived_ext (F ⋙ G).rightDerivedFunctorPlus (F ⋙ G).rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso C) _ _ _ ?_
  ext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [reassoc_of% (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app (Functor.whiskerLeft F τ) K),
    Functor.rightDerivedFunctorPlusComp_fac_app F G' K,
    reassoc_of% (Functor.rightDerivedFunctorPlusComp_fac_app F G K),
    (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans τ).naturality,
    reassoc_of% (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app τ (F.mapHomotopyCategoryPlus.obj K)),
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, mapHomotopyCategoryPlusNatTrans_whiskerLeft_comp]

/-- **The ported Leray comparison is natural in the outer functor**: for `τ : G ⟶ G'`,
`R^n(F ◁ τ)` followed by `rightDerivedCompObjIso F G'` is `rightDerivedCompObjIso F G` followed by `R^n τ` at `F M`.
Source: The Stacks Project (2026 online edition), Tag 015M (citation not checked against the text); ported
`Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`, `Stacks.DerivedIndexing.rightDerivedIso_hom_naturality`;
`rightDerivedFunctorPlusComp_naturality_right`; `ProperBaseChangeNaturality.trans_hom_naturality`,
`symm_hom_naturality`, `mapIso_hom_naturality`. -/
theorem rightDerivedCompObjIsoHomNaturality (F : C ⥤ D) [F.Additive] :
    ParabolicFibreDerived.RightDerivedCompObjIsoHomNaturality (E := E) F := by
  intro G G' _ _ τ hFG hFG' M hM n
  have h₁ := NatTrans.congr_app (Stacks.DerivedIndexing.rightDerivedIso_hom_naturality (Functor.whiskerLeft F τ) n) M
  have h₄ := NatTrans.congr_app (Stacks.DerivedIndexing.rightDerivedIso_hom_naturality τ n) (F.obj M)
  have h₂ := NatTrans.congr_app (rightDerivedFunctorPlusComp_naturality_right F τ)
    ((DerivedCategory.Plus.singleFunctor C 0).obj M)
  simp only [NatTrans.comp_app] at h₁ h₄ h₂
  unfold ParabolicFibreDerived.CompObjIsoHomSquare Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso
  exact ProperBaseChangeNaturality.trans_hom_naturality h₁
    (ProperBaseChangeNaturality.trans_hom_naturality
      (ProperBaseChangeNaturality.mapIso_hom_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ)) h₂)
      (ProperBaseChangeNaturality.trans_hom_naturality
        (ProperBaseChangeNaturality.mapIso_hom_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ))
          ((Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans τ).naturality
            (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom).symm)
        (ProperBaseChangeNaturality.symm_hom_naturality h₄)))

end Comparison

section Associativity

variable {C D₁ D₂ E : Type*} [Category* C] [Category* D₁] [Category* D₂] [Category* E] [Abelian C] [Abelian D₁]
  [Abelian D₂] [Abelian E]

/-- On bounded below homotopy categories, the identifications `(F₁ ⋙ F₂ ⋙ G)_* ≅ F₁_* ⋙ F₂_* ⋙ G_*` obtained by
splitting off `G` first or `F₁` first agree (degreewise both are identities).
Source: Mathlib `Functor.mapHomotopyCategoryPlusCompIso`, `Functor.mapHomologicalComplexCompIso`. -/
theorem mapHomotopyCategoryPlusCompIso_inv_assoc (F₁ : C ⥤ D₁) (F₂ : D₁ ⥤ D₂) (G : D₂ ⥤ E) [F₁.Additive]
    [F₂.Additive] [G.Additive] (K : HomotopyCategory.Plus C) :
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl ((F₁ ⋙ F₂) ⋙ G))).inv.app K ≫
        G.mapHomotopyCategoryPlus.map ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F₁ ⋙ F₂))).inv.app K) =
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F₁ ⋙ F₂ ⋙ G))).inv.app K ≫
        (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F₂ ⋙ G))).inv.app (F₁.mapHomotopyCategoryPlus.obj K) := by
  ext : 1
  obtain ⟨⟨K'⟩, _⟩ := K
  change (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Iso.refl ((F₁ ⋙ F₂) ⋙ G)).inv (ComplexShape.up ℤ)).app K') ≫
      (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex (Iso.refl (F₁ ⋙ F₂)).inv (ComplexShape.up ℤ)).app K')) =
    (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Iso.refl (F₁ ⋙ F₂ ⋙ G)).inv (ComplexShape.up ℤ)).app K') ≫
      (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Iso.refl (F₂ ⋙ G)).inv (ComplexShape.up ℤ)).app
          ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K'))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext i
  simp

variable [HasDerivedCategory C] [HasDerivedCategory D₁] [HasDerivedCategory D₂] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D₁] [EnoughInjectives D₂]

/-- **The canonical maps `R(G ∘ F) ⟶ RG ∘ RF` are associative.** For `F₁ : C ⥤ D₁`, `F₂ : D₁ ⥤ D₂`, `G : D₂ ⥤ E`,
splitting `R(G ∘ F₂ ∘ F₁)` as `RG ∘ R(F₂ ∘ F₁)` and then `R(F₂ ∘ F₁)` as `RF₂ ∘ RF₁` agrees with splitting it as
`R(G ∘ F₂) ∘ RF₁` and then `R(G ∘ F₂)` as `RG ∘ RF₂` (both sides are determined by their composites with the unit of
`R(G ∘ F₂ ∘ F₁)`, where both are the composite of the three units).
Source: The Stacks Project (2026 online edition), Tag 05T2 (citation not checked against the text); ported
`Functor.rightDerivedFunctorPlusComp_fac_app`, `Functor.rightDerivedFunctorPlusComp_naturality`; Mathlib
`Functor.rightDerived_ext`. -/
theorem rightDerivedFunctorPlusComp_assoc (F₁ : C ⥤ D₁) (F₂ : D₁ ⥤ D₂) (G : D₂ ⥤ E) [F₁.Additive]
    [F₂.Additive] [G.Additive] :
    Functor.rightDerivedFunctorPlusComp (F₁ ⋙ F₂) G ≫
        Functor.whiskerRight (Functor.rightDerivedFunctorPlusComp F₁ F₂) G.rightDerivedFunctorPlus =
      Functor.rightDerivedFunctorPlusComp F₁ (F₂ ⋙ G) ≫
        Functor.whiskerLeft F₁.rightDerivedFunctorPlus (Functor.rightDerivedFunctorPlusComp F₂ G) := by
  refine Functor.rightDerived_ext ((F₁ ⋙ F₂) ⋙ G).rightDerivedFunctorPlus
    ((F₁ ⋙ F₂) ⋙ G).rightDerivedFunctorPlusUnith (HomotopyCategory.Plus.quasiIso C) _ _ _ ?_
  refine NatTrans.ext (funext fun K ↦ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  show _ = (F₁ ⋙ F₂ ⋙ G).rightDerivedFunctorPlusUnith.app K ≫ _
  have hn := G.rightDerivedFunctorPlusUnith.naturality
    ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F₁ ⋙ F₂))).inv.app K)
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% (Functor.rightDerivedFunctorPlusComp_fac_app (F₁ ⋙ F₂) G K),
    reassoc_of% (Functor.rightDerivedFunctorPlusComp_fac_app F₁ (F₂ ⋙ G) K),
    ← Functor.map_comp, Functor.rightDerivedFunctorPlusComp_fac_app F₁ F₂ K,
    Functor.rightDerivedFunctorPlusComp_naturality F₂ G,
    reassoc_of% (Functor.rightDerivedFunctorPlusComp_fac_app F₂ G (F₁.mapHomotopyCategoryPlus.obj K)),
    Functor.map_comp, Functor.map_comp, ← reassoc_of% hn, ← Functor.map_comp_assoc,
    mapHomotopyCategoryPlusCompIso_inv_assoc, Functor.map_comp_assoc]

omit [HasDerivedCategory C] [HasDerivedCategory D₁] [HasDerivedCategory D₂] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D₁] [EnoughInjectives D₂] in
/-- On bounded below homotopy categories, `F(M)[0] ≅ (F M)[0]` is compatible with composition: for `F₁ ⋙ F₂` it is
the identification `(F₁ ⋙ F₂)_* ≅ F₁_* ⋙ F₂_*`, then `F₂` applied to the one for `F₁`, then the one for `F₂`
(degreewise in degree `0` all are the identifications `(single M)^0 ≅ M`).
Source: Mathlib `HomologicalComplex.singleMapHomologicalComplex_hom_app_self`,
`HomologicalComplex.to_single_hom_ext`; ported `LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso`. -/
theorem mapHomotopyCategoryPlusSingleObjIso_comp (F₁ : C ⥤ D₁) (F₂ : D₁ ⥤ D₂) [F₁.Additive] [F₂.Additive]
    (M : C) :
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F₁ ⋙ F₂))).inv.app
          ((HomotopyCategory.Plus.singleFunctor C 0).obj M) ≫
        F₂.mapHomotopyCategoryPlus.map (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F₁ 0 M).hom ≫
        (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F₂ 0 (F₁.obj M)).hom =
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso (F₁ ⋙ F₂) 0 M).hom := by
  have hμ : (HomotopyCategory.Plus.ι D₂).map
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso (F₁ ⋙ F₂) 0 M).hom =
        (HomotopyCategory.quotient D₂ (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex (F₁ ⋙ F₂) (ComplexShape.up ℤ) 0).hom.app M) :=
    Functor.map_preimage _ _
  have hμ₁ : ∀ (X : C), (HomotopyCategory.Plus.ι D₁).map
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F₁ 0 X).hom =
        (HomotopyCategory.quotient D₁ (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F₁ (ComplexShape.up ℤ) 0).hom.app X) :=
    fun X ↦ Functor.map_preimage _ _
  have hμ₂ : ∀ (X : D₁), (HomotopyCategory.Plus.ι D₂).map
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F₂ 0 X).hom =
        (HomotopyCategory.quotient D₂ (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F₂ (ComplexShape.up ℤ) 0).hom.app X) :=
    fun X ↦ Functor.map_preimage _ _
  have hF₂ : (HomotopyCategory.Plus.ι D₂).map (F₂.mapHomotopyCategoryPlus.map
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F₁ 0 M).hom) =
      (F₂.mapHomotopyCategory (ComplexShape.up ℤ)).map ((HomotopyCategory.Plus.ι D₁).map
        (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F₁ 0 M).hom) := rfl
  have hi : (HomotopyCategory.Plus.ι D₂).map ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F₁ ⋙ F₂))).inv.app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj M)) =
      (HomotopyCategory.quotient D₂ (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (Iso.refl (F₁ ⋙ F₂)).inv (ComplexShape.up ℤ)).app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)) := rfl
  have hchain : (NatTrans.mapHomologicalComplex (Iso.refl (F₁ ⋙ F₂)).inv (ComplexShape.up ℤ)).app
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M) ≫
      (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F₁ (ComplexShape.up ℤ) 0).hom.app M) ≫
      (HomologicalComplex.singleMapHomologicalComplex F₂ (ComplexShape.up ℤ) 0).hom.app (F₁.obj M) =
      (HomologicalComplex.singleMapHomologicalComplex (F₁ ⋙ F₂) (ComplexShape.up ℤ) 0).hom.app M := by
    refine HomologicalComplex.to_single_hom_ext ?_
    simp [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  have h := congrArg (HomotopyCategory.quotient D₂ (ComplexShape.up ℤ)).map hchain
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  apply (HomotopyCategory.Plus.ι D₂).map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hF₂, hμ₁, hμ₂, hi, hμ]
  exact h

omit [HasDerivedCategory E] [EnoughInjectives D₁] [EnoughInjectives D₂] in
/-- The isomorphism `RF(M[0]) ≅ F(M)[0]` for an `F`-acyclic `M`, read against the unit of `RF` at `M[0]`.
Source: ported `LerayDegreewise.rightDerivedFunctorPlusSingleObjIso` (definition). -/
theorem rightDerivedFunctorPlusSingleObjIso_unit (F : C ⥤ D₁) [F.Additive] (M : C) (hM : F.rightAcyclic M) :
    F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M) ≫
        F.rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom =
      DerivedCategory.Plus.Qh.map (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F 0 M).hom ≫
        ((Functor.singleFunctorPlusIsoCompQh (A := D₁) 0).app (F.obj M)).inv := by
  simp only [Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, asIso_inv, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, IsIso.hom_inv_id_assoc]

omit [HasDerivedCategory E] [EnoughInjectives D₂] in
/-- **`RF(M[0]) ≅ F(M)[0]` is compatible with composition.** For `M` acyclic for `F₁` and for `F₁ ⋙ F₂`, and `F₁ M`
acyclic for `F₂`, the isomorphism for `F₁ ⋙ F₂` is the canonical map `R(F₂ ∘ F₁) ⟶ RF₂ ∘ RF₁`, then `RF₂` of the
isomorphism for `F₁`, then the isomorphism for `F₂`.
Source: ported `LerayDegreewise.rightDerivedFunctorPlusSingleObjIso`, `Functor.rightDerivedFunctorPlusComp_fac_app`;
`mapHomotopyCategoryPlusSingleObjIso_comp`. -/
theorem rightDerivedFunctorPlusSingleObjIso_comp (F₁ : C ⥤ D₁) (F₂ : D₁ ⥤ D₂) [F₁.Additive] [F₂.Additive]
    (M : C) (hM₁ : F₁.rightAcyclic M) (hM₂ : F₂.rightAcyclic (F₁.obj M)) (hM : (F₁ ⋙ F₂).rightAcyclic M) :
    (Functor.rightDerivedFunctorPlusComp F₁ F₂).app ((DerivedCategory.Plus.singleFunctor C 0).obj M) ≫
        F₂.rightDerivedFunctorPlus.map (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F₁ M hM₁).hom ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F₂ (F₁.obj M) hM₂).hom =
      (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso (F₁ ⋙ F₂) M hM).hom := by
  have h₁₂ := rightDerivedFunctorPlusSingleObjIso_unit (F₁ ⋙ F₂) M hM
  have hiso : IsIso ((F₁ ⋙ F₂).rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M)) := by
    have : IsIso ((F₁ ⋙ F₂).rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M) ≫
        (F₁ ⋙ F₂).rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso (F₁ ⋙ F₂) M hM).hom) := by
      rw [h₁₂]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      ((F₁ ⋙ F₂).rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso (F₁ ⋙ F₂) M hM).hom)
  have c₁ := congrArg F₂.rightDerivedFunctorPlus.map (rightDerivedFunctorPlusSingleObjIso_unit F₁ M hM₁)
  simp only [Functor.map_comp] at c₁
  have c₂ := rightDerivedFunctorPlusSingleObjIso_unit F₂ (F₁.obj M) hM₂
  have hn := F₂.rightDerivedFunctorPlusUnith.naturality
    (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F₁ 0 M).hom
  simp only [Functor.comp_map] at hn
  rw [← cancel_epi ((F₁ ⋙ F₂).rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv),
    ← cancel_epi ((F₁ ⋙ F₂).rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M)), h₁₂,
    (Functor.rightDerivedFunctorPlusComp F₁ F₂).naturality_assoc, Functor.comp_map]
  simp only [Functor.comp_obj]
  rw [reassoc_of% (Functor.rightDerivedFunctorPlusComp_fac_app F₁ F₂ ((HomotopyCategory.Plus.singleFunctor C 0).obj M)),
    reassoc_of% c₁, ← reassoc_of% hn, c₂, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
    mapHomotopyCategoryPlusSingleObjIso_comp]

omit [HasDerivedCategory C] [HasDerivedCategory D₁] [HasDerivedCategory D₂] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D₁] [EnoughInjectives D₂] in
/-- Cancelling `e.inv.app Y ≫ e.hom.app Y` inside a composite. -/
private theorem comp_inv_app_comp_hom_app {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {Φ Ψ : 𝒞 ⥤ 𝒟} (e : Φ ≅ Ψ)
    (Y : 𝒞) {W X₁ X₂ Z : 𝒟} (a : W ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ Ψ.obj Y) (r : Ψ.obj Y ⟶ Z) :
    (a ≫ b ≫ c ≫ e.inv.app Y) ≫ e.hom.app Y ≫ r = a ≫ b ≫ c ≫ r := by
  simp

omit [EnoughInjectives D₂] in
/-- The ported comparison `R^n(G ∘ F)(M) ≅ R^nG(F M)`, written out as a composite of maps.
Source: ported `LerayDegreewise.rightDerivedCompObjIso`, `DerivedPushforwardSections.compIso_hom` (definitions). -/
theorem rightDerivedCompObjIso_hom_eq (F : C ⥤ D₁) (G : D₁ ⥤ E) [F.Additive] [G.Additive]
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) (M : C) (hM : F.rightAcyclic M) (n : ℕ) :
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n).hom =
      (Stacks.DerivedIndexing.rightDerivedIso (F ⋙ G) n).hom.app M ≫
        (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).map
          ((Functor.rightDerivedFunctorPlusComp F G).app ((DerivedCategory.Plus.singleFunctor C 0).obj M)) ≫
        (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).map
          (G.rightDerivedFunctorPlus.map (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom) ≫
        (Stacks.DerivedIndexing.rightDerivedIso G n).inv.app (F.obj M) :=
  rfl

/-- **The ported Leray comparison is associative.** For `F₁ : C ⥤ D₁`, `F₂ : D₁ ⥤ D₂`, `G : D₂ ⥤ E` and the
acyclicity hypotheses of the three comparisons, `R^n(G ∘ F₂ ∘ F₁)(M) ≅ R^nG(F₂ F₁ M)` through `F₁ ⋙ F₂` is the
comparison through `F₁` followed by the comparison through `F₂` at `F₁ M`. Source: The Stacks Project (2026
online edition), Tag 015M (citation not checked against the text); `rightDerivedFunctorPlusComp_assoc`,
`rightDerivedFunctorPlusSingleObjIso_comp`; ported `LerayDegreewise.rightDerivedCompObjIso`. -/
theorem rightDerivedCompObjIso_hom_assoc (F₁ : C ⥤ D₁) (F₂ : D₁ ⥤ D₂) (G : D₂ ⥤ E) [F₁.Additive]
    [F₂.Additive] [G.Additive] (h₁ : ∀ I : C, Injective I → (F₂ ⋙ G).rightAcyclic (F₁.obj I))
    (h₂ : ∀ I : D₁, Injective I → G.rightAcyclic (F₂.obj I))
    (h₁₂ : ∀ I : C, Injective I → G.rightAcyclic ((F₁ ⋙ F₂).obj I)) (M : C) (hM₁ : F₁.rightAcyclic M)
    (hM₂ : F₂.rightAcyclic (F₁.obj M)) (hM : (F₁ ⋙ F₂).rightAcyclic M) (n : ℕ) :
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (F₁ ⋙ F₂) G h₁₂ M hM n).hom =
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F₁ (F₂ ⋙ G) h₁ M hM₁ n).hom ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F₂ G h₂ (F₁.obj M) hM₂ n).hom := by
  have hA := NatTrans.congr_app (rightDerivedFunctorPlusComp_assoc F₁ F₂ G)
    ((DerivedCategory.Plus.singleFunctor C 0).obj M)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hA
  have hN := (Functor.rightDerivedFunctorPlusComp F₂ G).naturality
    (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F₁ M hM₁).hom
  simp only [Functor.comp_map] at hN
  have key : (Functor.rightDerivedFunctorPlusComp (F₁ ⋙ F₂) G).app ((DerivedCategory.Plus.singleFunctor C 0).obj M) ≫
      G.rightDerivedFunctorPlus.map (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso (F₁ ⋙ F₂) M hM).hom =
      (Functor.rightDerivedFunctorPlusComp F₁ (F₂ ⋙ G)).app ((DerivedCategory.Plus.singleFunctor C 0).obj M) ≫
        (F₂ ⋙ G).rightDerivedFunctorPlus.map
          (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F₁ M hM₁).hom ≫
        (Functor.rightDerivedFunctorPlusComp F₂ G).app ((DerivedCategory.Plus.singleFunctor D₁ 0).obj (F₁.obj M)) ≫
        G.rightDerivedFunctorPlus.map
          (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F₂ (F₁.obj M) hM₂).hom := by
    rw [← rightDerivedFunctorPlusSingleObjIso_comp F₁ F₂ M hM₁ hM₂ hM, reassoc_of% hN, ← reassoc_of% hA,
      Functor.map_comp, Functor.map_comp]
  have key' := congrArg (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).map key
  simp only [Functor.map_comp] at key'
  rw [rightDerivedCompObjIso_hom_eq (F₁ ⋙ F₂) G h₁₂ M hM n, rightDerivedCompObjIso_hom_eq F₁ (F₂ ⋙ G) h₁ M hM₁ n,
    rightDerivedCompObjIso_hom_eq F₂ G h₂ (F₁.obj M) hM₂ n]
  erw [reassoc_of% key']
  exact (comp_inv_app_comp_hom_app (Stacks.DerivedIndexing.rightDerivedIso (F₂ ⋙ G) n) (F₁.obj M) _ _ _ _).symm

end Associativity

section TubePullback

variable {S : Type} [TopologicalSpace S] [LocallyPathConnectedSpace S]

/-- **The tube pullback over a chart (the remaining input of the tube classes).** Over the chart at `a`, one map `Φ`
from `R¹Γ(Z_a, j_*𝒱_{Z_a})` to the derived sections of `j_*𝒱` over the tube `π⁻¹(V_a)` that every fibre restriction
`tubeFibreDerived P a x hx` (`x ∈ V_a`) splits. The intended `Φ` is `pr_Z^*`: the derived pullback along
`pr_Z ∘ φ : π⁻¹(V_a) → Z_a` followed by the tube sheaf isomorphism; `Φ ≫ tubeFibreDerived = 𝟙` is then step 3 (the
naturality and associativity of the ported comparison in this file, and the slice identity `pr_Z ∘ φ ∘ φ⁻¹(x, -) = id`).
Source: The Stacks Project (2026 online edition), Tag 09V5 (citation not checked against the text). -/
def TubePullbackSection (P : ParabolicFamily S) (a : S) : Prop :=
  ∃ Φ : ((Stacks.Topology.sectionsFunctor (TopCat.of (P.chart a).Z)).rightDerived 1).obj
        (complementPushforward (P.chart a).DZ (P.chart a).𝒱Z) ⟶
      ((Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom P.π) ⋙
        ProperBaseChangeTube.sectionsOver (P.chart a).V).rightDerived 1).obj (complementPushforward P.D P.𝒱),
    ∀ (x : S) (hx : x ∈ (P.chart a).V), Φ ≫ ParabolicFibreDerived.tubeFibreDerived P a x hx = 𝟙 _

set_option maxRecDepth 8000 in
/-- **The tube classes from the tube pullback**: the class `c'` is `Φ c`.
Source: `TubePullbackSection` (definition); Mathlib `ConcreteCategory.congr_hom`. -/
theorem tubeFibreClasses_of_tubePullbackSection (P : ParabolicFamily S) (h : ∀ a, TubePullbackSection P a) :
    ParabolicFibreDerived.TubeFibreClasses P := by
  intro a c
  obtain ⟨Φ, hΦ⟩ := h a
  refine ⟨Φ c, fun x hx ↦ ?_⟩
  have h1 := ConcreteCategory.congr_hom (hΦ x hx) c
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h1

/-- **Unit F-PBC-3 from the tube pullback**: `LocallyConstantOnChartsDerived` for every rational form.
Source: `tubeFibreClasses_of_tubePullbackSection`;
`ParabolicFibreDerived.locallyConstantOnChartsDerived_of_tubeFibreClasses`. -/
theorem locallyConstantOnChartsDerived_of_tubePullbackSection (P : ParabolicFamily S)
    (H : LocallyConstantHigherDirectImage P 1) (h : ∀ a, TubePullbackSection P a) :
    ParabolicFibreDerived.LocallyConstantOnChartsDerived P H :=
  ParabolicFibreDerived.locallyConstantOnChartsDerived_of_tubeFibreClasses P H
    (tubeFibreClasses_of_tubePullbackSection P h)

end TubePullback

end HodgeLean.Foundations.Library.SheafLocalSystem.TubeFibreClasses
