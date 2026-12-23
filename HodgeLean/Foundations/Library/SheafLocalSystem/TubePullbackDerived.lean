module

public import HodgeLean.Foundations.Library.SheafLocalSystem.TubeFibreClasses

@[expose] public section

/-!
# The derived pullback on global sections and its composition law (track F-PBC, step 2 of the fpbc3 route)

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the stalk of `R¹a_*K` is the cohomology of the fibre; proper base change
for the family of curves is taken as standard there). The derived pullback `R^nΓ(Z, N) ⟶ R^nΓ(Y, h^*N)` with its
composition law, defined once, generically, without the acyclicity hypothesis `hFG`; The Stacks Project (2026 online
edition), Tag 05T2 (the comparison `R(G ∘ F) ⟶ RG ∘ RF`) and Tag 015M (neither citation checked against the text).

**Generic layer.** `rightDerivedCompObjHom F G M hM n : R^n(G ∘ F)(M) ⟶ R^nG(F M)` is the ported comparison
`Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso` read as a map: the same four factors, with the canonical map
`R(G ∘ F) ⟶ RG ∘ RF` in place of its inverse-free upgrade `DerivedPushforwardSections.compIso`, so no hypothesis `hFG`
(injectives of the source go to `G`-acyclics) is needed.

* `rightDerivedCompObjIso_hom_eq_hom`: under `hFG` the ported isomorphism has this map as its forward map (by
  definition);
* `rightDerivedCompObjHom_naturality_right`, `rightDerivedCompObjHom_naturality_obj`,
  `rightDerivedCompObjHom_naturality_left`: natural in `G`, in `M` and in `F`;
* `rightDerivedCompObjHom_assoc`: associative for `F₁ ⋙ F₂`;
* `rightDerivedCompObjHom_id`: the identity for `F = 𝟭` (an idempotent isomorphism).

The naturality in `F` rests on two chain-level identities on bounded below homotopy categories
(`mapHomotopyCategoryPlusNatTrans_whiskerRight_comp`, `mapHomotopyCategoryPlusSingleObjIso_naturality_left`) and their
derived consequences (`rightDerivedFunctorPlusComp_naturality_left`,
`rightDerivedFunctorPlusSingleObjIso_naturality_left`).

**Sheaf layer.** For `h : Y ⟶ Z` in `TopCat`:

* `sectionsPullbackNat h : Γ(Z, -) ⟶ Γ(Y, h^*(-))`, global sections of the unit of `h^* ⊣ h_*` (for a homeomorphism
  its inverse is main's `ParabolicFibreDerived.sectionsIsoPullbackInv`, `sectionsIsoPullbackInv_hom`);
* `derivedPullback h N n : R^nΓ(Z, N) ⟶ R^nΓ(Y, h^*N)`, the derived map of `sectionsPullbackNat h` followed by
  `rightDerivedCompObjHom` (the inverse image is exact, so every sheaf is acyclic for it);
* `derivedPullback_naturality` (in `N`), `derivedPullback_comp` (`(k ≫ h)^♯` against `h^♯` then `k^♯`, through
  `pullbackCompIso`), `derivedPullback_id` (through `pullbackIdIso`).

No choice: every map here is a composite of named natural transformations and of the ported comparison factors.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.AbelianColimit (sheafPullback)

namespace HodgeLean.Foundations.Library.SheafLocalSystem.TubePullbackDerived

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Squares

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]

/-- Two commuting squares, pasted along a common edge, give a commuting square for the composites.
Source: Mathlib `CategoryTheory.Category.assoc`. -/
theorem comp_naturality {X X' Y Y' Z Z' : 𝒞} {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    {e : X ⟶ Y} {e' : X' ⟶ Y'} {k : Y ⟶ Z} {k' : Y' ⟶ Z'} (h₁ : a ≫ e' = e ≫ b)
    (h₂ : b ≫ k' = k ≫ c) : a ≫ e' ≫ k' = (e ≫ k) ≫ c := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- A functor carries a commuting square to one.
Source: Mathlib `CategoryTheory.Functor.map_comp`. -/
theorem map_naturality (Φ : 𝒞 ⥤ 𝒟) {X X' Y Y' : 𝒞} {a : X ⟶ X'} {b : Y ⟶ Y'} {e : X ⟶ Y}
    {e' : X' ⟶ Y'} (h : a ≫ e' = e ≫ b) : Φ.map a ≫ Φ.map e' = Φ.map e ≫ Φ.map b := by
  rw [← Φ.map_comp, h, Φ.map_comp]

/-- Cancelling `e.inv.app Y ≫ e.hom.app Y` inside a composite.
Source: Mathlib `CategoryTheory.Iso.inv_hom_id_app`. -/
theorem comp_inv_app_comp_hom_app {Φ Ψ : 𝒞 ⥤ 𝒟} (e : Φ ≅ Ψ)
    (Y : 𝒞) {W X₁ X₂ Z : 𝒟} (a : W ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ Ψ.obj Y) (r : Ψ.obj Y ⟶ Z) :
    (a ≫ b ≫ c ≫ e.inv.app Y) ≫ e.hom.app Y ≫ r = a ≫ b ≫ c ≫ r := by
  simp

end Squares

section ChainLevel

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]

/-- On bounded below homotopy categories, the transformation induced by `β ▷ G` is `G` applied to the one induced by
`β`, read through the identifications `(F ⋙ G)_* ≅ F_* ⋙ G_*` (degreewise both are `G(β_{K^i})`).
Source: Mathlib `Functor.mapHomotopyCategoryPlusCompIso`, `Functor.mapHomologicalComplexCompIso`; ported
`Functor.mapHomotopyCategoryPlusNatTrans`. -/
theorem mapHomotopyCategoryPlusNatTrans_whiskerRight_comp {F F' : C ⥤ D} [F.Additive] [F'.Additive]
    (β : F ⟶ F') (G : D ⥤ E) [G.Additive] (K : HomotopyCategory.Plus C) :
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

/-- On bounded below homotopy categories, `F(M)[0] ≅ (F M)[0]` is natural in `F` (degreewise in degree `0` both
sides are `β_M` read through `(single M)^0 ≅ M`).
Source: Mathlib `HomologicalComplex.singleMapHomologicalComplex_hom_app_self`,
`HomologicalComplex.to_single_hom_ext`; ported `LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso`. -/
theorem mapHomotopyCategoryPlusSingleObjIso_naturality_left {F F' : C ⥤ D} [F.Additive] [F'.Additive]
    (β : F ⟶ F') (M : C) :
    (Functor.mapHomotopyCategoryPlusNatTrans β).app ((HomotopyCategory.Plus.singleFunctor C 0).obj M) ≫
        (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F' 0 M).hom =
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F 0 M).hom ≫
        (HomotopyCategory.Plus.singleFunctor D 0).map (β.app M) := by
  have hμ : (HomotopyCategory.Plus.ι D).map
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F 0 M).hom =
        (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M) :=
    Functor.map_preimage _ _
  have hμ' : (HomotopyCategory.Plus.ι D).map
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F' 0 M).hom =
        (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) 0).hom.app M) :=
    Functor.map_preimage _ _
  have hβ : (HomotopyCategory.Plus.ι D).map ((Functor.mapHomotopyCategoryPlusNatTrans β).app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj M)) =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)) := rfl
  have hs : (HomotopyCategory.Plus.ι D).map ((HomotopyCategory.Plus.singleFunctor D 0).map (β.app M)) =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).map (β.app M)) := rfl
  have hchain : (NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M) ≫
      (HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) 0).hom.app M =
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M ≫
        (HomologicalComplex.single D (ComplexShape.up ℤ) 0).map (β.app M) := by
    refine HomologicalComplex.to_single_hom_ext ?_
    simp [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, HomologicalComplex.single_map_f_self]
  have h := congrArg (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map hchain
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  apply (HomotopyCategory.Plus.ι D).map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hβ, hμ, hμ', hs]
  exact h

end ChainLevel

section Comparison

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives C] [EnoughInjectives D]

/-- **The comparison `R^n(G ∘ F)(M) ⟶ R^nG(F M)` for an `F`-acyclic `M`, without `hFG`.** The four factors of the
ported `LerayDegreewise.rightDerivedCompObjIso`, with the canonical map `R(G ∘ F) ⟶ RG ∘ RF` in the second place.
Source: The Stacks Project (2026 online edition), Tag 05T2 (citation not checked against the text); ported
`Stacks.DerivedIndexing.rightDerivedIso`, `Functor.rightDerivedFunctorPlusComp`,
`LerayDegreewise.rightDerivedFunctorPlusSingleObjIso`. -/
def rightDerivedCompObjHom (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] (M : C) (hM : F.rightAcyclic M)
    (n : ℕ) : ((F ⋙ G).rightDerived n).obj M ⟶ (G.rightDerived n).obj (F.obj M) :=
  (Stacks.DerivedIndexing.rightDerivedIso (F ⋙ G) n).hom.app M ≫
    (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).map
      ((Functor.rightDerivedFunctorPlusComp F G).app ((DerivedCategory.Plus.singleFunctor C 0).obj M)) ≫
    (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).map
      (G.rightDerivedFunctorPlus.map (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom) ≫
    (Stacks.DerivedIndexing.rightDerivedIso G n).inv.app (F.obj M)

/-- Under `hFG`, the ported comparison isomorphism has `rightDerivedCompObjHom` as its forward map.
Source: `TubeFibreClasses.rightDerivedCompObjIso_hom_eq` (definitions). -/
theorem rightDerivedCompObjIso_hom_eq_hom (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) (M : C) (hM : F.rightAcyclic M) (n : ℕ) :
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n).hom =
      rightDerivedCompObjHom F G M hM n :=
  TubeFibreClasses.rightDerivedCompObjIso_hom_eq F G hFG M hM n

/-- **The comparison is natural in the outer functor.** For `τ : G ⟶ G'`, `R^n(F ◁ τ)` followed by the comparison for
`G'` is the comparison for `G` followed by `R^n τ` at `F M`.
Source: `TubeFibreClasses.rightDerivedFunctorPlusComp_naturality_right`; ported
`Stacks.DerivedIndexing.rightDerivedIso_hom_naturality`. -/
theorem rightDerivedCompObjHom_naturality_right (F : C ⥤ D) [F.Additive] {G G' : D ⥤ E} [G.Additive]
    [G'.Additive] (τ : G ⟶ G') (M : C) (hM : F.rightAcyclic M) (n : ℕ) :
    (NatTrans.rightDerived (Functor.whiskerLeft F τ) n).app M ≫ rightDerivedCompObjHom F G' M hM n =
      rightDerivedCompObjHom F G M hM n ≫ (NatTrans.rightDerived τ n).app (F.obj M) := by
  have h₁ := NatTrans.congr_app (Stacks.DerivedIndexing.rightDerivedIso_hom_naturality (Functor.whiskerLeft F τ) n) M
  have h₄ := NatTrans.congr_app (Stacks.DerivedIndexing.rightDerivedIso_hom_naturality τ n) (F.obj M)
  have h₂ := NatTrans.congr_app (TubeFibreClasses.rightDerivedFunctorPlusComp_naturality_right F τ)
    ((DerivedCategory.Plus.singleFunctor C 0).obj M)
  simp only [NatTrans.comp_app] at h₁ h₄ h₂
  unfold rightDerivedCompObjHom
  exact comp_naturality h₁
    (comp_naturality (map_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ)) h₂)
      (comp_naturality
        (map_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ))
          ((Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans τ).naturality
            (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom).symm)
        (ProperBaseChangeNaturality.symm_hom_naturality (e := (Stacks.DerivedIndexing.rightDerivedIso G n).app (F.obj M))
          (e' := (Stacks.DerivedIndexing.rightDerivedIso G' n).app (F.obj M)) h₄)))

/-- **The comparison is natural in the object.** For `u : M ⟶ M'` between `F`-acyclic objects.
See `ProperBaseChangeNaturality.rightDerivedFunctorPlusSingleObjIso_hom_naturality`; ported
`Functor.rightDerivedFunctorPlusComp` (a natural transformation), `Stacks.DerivedIndexing.rightDerivedIso`. -/
theorem rightDerivedCompObjHom_naturality_obj (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] {M M' : C}
    (u : M ⟶ M') (hM : F.rightAcyclic M) (hM' : F.rightAcyclic M') (n : ℕ) :
    ((F ⋙ G).rightDerived n).map u ≫ rightDerivedCompObjHom F G M' hM' n =
      rightDerivedCompObjHom F G M hM n ≫ (G.rightDerived n).map (F.map u) := by
  unfold rightDerivedCompObjHom
  exact comp_naturality ((Stacks.DerivedIndexing.rightDerivedIso (F ⋙ G) n).hom.naturality u)
    (comp_naturality
      (map_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ))
        ((Functor.rightDerivedFunctorPlusComp F G).naturality ((DerivedCategory.Plus.singleFunctor C 0).map u)))
      (comp_naturality
        (map_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ))
          (map_naturality G.rightDerivedFunctorPlus
            (ProperBaseChangeNaturality.rightDerivedFunctorPlusSingleObjIso_hom_naturality F u hM hM')))
        ((Stacks.DerivedIndexing.rightDerivedIso G n).inv.naturality (F.map u))))

/-- **The canonical comparison `R(G ∘ F) ⟶ RG ∘ RF` is natural in `F`.** For `β : F ⟶ F'`, the transformation of
right derived functors induced by `β ▷ G`, followed by the comparison for `F'`, is the comparison for `F` followed by
`Rβ ▷ RG` (both sides are determined by their composites with the unit of `R(G ∘ F)`).
Source: The Stacks Project (2026 online edition), Tag 05T2 (citation not checked against the text); ported
`Functor.rightDerivedFunctorPlusComp_fac_app`, `Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app`; Mathlib
`Functor.rightDerived_ext`. -/
theorem rightDerivedFunctorPlusComp_naturality_left {F F' : C ⥤ D} [F.Additive] [F'.Additive] (β : F ⟶ F')
    (G : D ⥤ E) [G.Additive] :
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
    ← G.rightDerivedFunctorPlus.map_comp, Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app β K,
    G.rightDerivedFunctorPlus.map_comp, ← reassoc_of% hn, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    mapHomotopyCategoryPlusNatTrans_whiskerRight_comp]

omit [HasDerivedCategory E] [EnoughInjectives D] in
/-- **`RF(M[0]) ≅ F(M)[0]` is natural in `F`.** For `β : F ⟶ F'` and `M` acyclic for both, the transformation
`Rβ` at `M[0]` followed by the isomorphism for `F'` is the isomorphism for `F` followed by `β_M[0]`.
Source: `TubeFibreClasses.rightDerivedFunctorPlusSingleObjIso_unit`,
`mapHomotopyCategoryPlusSingleObjIso_naturality_left`; ported
`Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app`. -/
theorem rightDerivedFunctorPlusSingleObjIso_naturality_left {F F' : C ⥤ D} [F.Additive] [F'.Additive]
    (β : F ⟶ F') (M : C) (hM : F.rightAcyclic M) (hM' : F'.rightAcyclic M) :
    (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans β).app ((DerivedCategory.Plus.singleFunctor C 0).obj M) ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F' M hM').hom =
      (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom ≫
        (DerivedCategory.Plus.singleFunctor D 0).map (β.app M) := by
  have hu := TubeFibreClasses.rightDerivedFunctorPlusSingleObjIso_unit F M hM
  have hu' := TubeFibreClasses.rightDerivedFunctorPlusSingleObjIso_unit F' M hM'
  have hiso : IsIso (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M)) := by
    have : IsIso (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M) ≫
        F.rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom) := by
      rw [hu]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      (F.rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom)
  have hn2 : DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.singleFunctor D 0).map (β.app M)) ≫
      ((Functor.singleFunctorPlusIsoCompQh (A := D) 0).app (F'.obj M)).inv =
      ((Functor.singleFunctorPlusIsoCompQh (A := D) 0).app (F.obj M)).inv ≫
        (DerivedCategory.Plus.singleFunctor D 0).map (β.app M) :=
    (Functor.singleFunctorPlusIsoCompQh (A := D) 0).inv.naturality (β.app M)
  rw [← cancel_epi (F.rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv),
    ← cancel_epi (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M)),
    reassoc_of% hu,
    reassoc_of% ((Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans β).naturality
      ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).app M).inv)]
  simp only [Functor.comp_obj]
  rw [reassoc_of% (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans_app β
      ((HomotopyCategory.Plus.singleFunctor C 0).obj M)), hu', ← hn2, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, mapHomotopyCategoryPlusSingleObjIso_naturality_left]

/-- **The comparison is natural in the inner functor.** For `β : F ⟶ F'` and `M` acyclic for both, `R^n(β ▷ G)` at
`M` followed by the comparison for `F'` is the comparison for `F` followed by `R^nG(β_M)`.
Source: `rightDerivedFunctorPlusComp_naturality_left`, `rightDerivedFunctorPlusSingleObjIso_naturality_left`; ported
`Stacks.DerivedIndexing.rightDerivedIso_hom_naturality`. -/
theorem rightDerivedCompObjHom_naturality_left {F F' : C ⥤ D} [F.Additive] [F'.Additive] (β : F ⟶ F')
    (G : D ⥤ E) [G.Additive] (M : C) (hM : F.rightAcyclic M) (hM' : F'.rightAcyclic M) (n : ℕ) :
    (NatTrans.rightDerived (Functor.whiskerRight β G) n).app M ≫ rightDerivedCompObjHom F' G M hM' n =
      rightDerivedCompObjHom F G M hM n ≫ (G.rightDerived n).map (β.app M) := by
  have h₁ := NatTrans.congr_app (Stacks.DerivedIndexing.rightDerivedIso_hom_naturality (Functor.whiskerRight β G) n) M
  have h₂ := NatTrans.congr_app (rightDerivedFunctorPlusComp_naturality_left β G)
    ((DerivedCategory.Plus.singleFunctor C 0).obj M)
  simp only [NatTrans.comp_app] at h₁ h₂
  unfold rightDerivedCompObjHom
  exact comp_naturality h₁
    (comp_naturality (map_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ)) h₂)
      (comp_naturality
        (map_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ))
          (map_naturality G.rightDerivedFunctorPlus (rightDerivedFunctorPlusSingleObjIso_naturality_left β M hM hM')))
        ((Stacks.DerivedIndexing.rightDerivedIso G n).inv.naturality (β.app M))))

end Comparison

section Associativity

variable {C D₁ D₂ E : Type*} [Category* C] [Category* D₁] [Category* D₂] [Category* E] [Abelian C] [Abelian D₁]
  [Abelian D₂] [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D₁] [HasDerivedCategory D₂]
  [HasDerivedCategory E] [EnoughInjectives C] [EnoughInjectives D₁] [EnoughInjectives D₂]

/-- **The comparison is associative.** For `F₁ : C ⥤ D₁`, `F₂ : D₁ ⥤ D₂`, `G : D₂ ⥤ E`, the comparison through
`F₁ ⋙ F₂` is the comparison through `F₁` (outer functor `F₂ ⋙ G`) followed by the comparison through `F₂` at `F₁ M`.
Source: The Stacks Project (2026 online edition), Tag 015M (citation not checked against the text);
`TubeFibreClasses.rightDerivedFunctorPlusComp_assoc`, `TubeFibreClasses.rightDerivedFunctorPlusSingleObjIso_comp`. -/
theorem rightDerivedCompObjHom_assoc (F₁ : C ⥤ D₁) (F₂ : D₁ ⥤ D₂) (G : D₂ ⥤ E) [F₁.Additive] [F₂.Additive]
    [G.Additive] (M : C) (hM₁ : F₁.rightAcyclic M) (hM₂ : F₂.rightAcyclic (F₁.obj M))
    (hM : (F₁ ⋙ F₂).rightAcyclic M) (n : ℕ) :
    rightDerivedCompObjHom (F₁ ⋙ F₂) G M hM n =
      rightDerivedCompObjHom F₁ (F₂ ⋙ G) M hM₁ n ≫ rightDerivedCompObjHom F₂ G (F₁.obj M) hM₂ n := by
  have hA := NatTrans.congr_app (TubeFibreClasses.rightDerivedFunctorPlusComp_assoc F₁ F₂ G)
    ((DerivedCategory.Plus.singleFunctor C 0).obj M)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hA
  have hN := (Functor.rightDerivedFunctorPlusComp F₂ G).naturality
    (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F₁ M hM₁).hom
  simp only [Functor.comp_map] at hN
  have key : (Functor.rightDerivedFunctorPlusComp (F₁ ⋙ F₂) G).app ((DerivedCategory.Plus.singleFunctor C 0).obj M) ≫
      G.rightDerivedFunctorPlus.map
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso (F₁ ⋙ F₂) M hM).hom =
      (Functor.rightDerivedFunctorPlusComp F₁ (F₂ ⋙ G)).app ((DerivedCategory.Plus.singleFunctor C 0).obj M) ≫
        (F₂ ⋙ G).rightDerivedFunctorPlus.map
          (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F₁ M hM₁).hom ≫
        (Functor.rightDerivedFunctorPlusComp F₂ G).app ((DerivedCategory.Plus.singleFunctor D₁ 0).obj (F₁.obj M)) ≫
        G.rightDerivedFunctorPlus.map
          (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F₂ (F₁.obj M) hM₂).hom := by
    rw [← TubeFibreClasses.rightDerivedFunctorPlusSingleObjIso_comp F₁ F₂ M hM₁ hM₂ hM, reassoc_of% hN,
      ← reassoc_of% hA, Functor.map_comp, Functor.map_comp]
  have key' := congrArg (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).map key
  simp only [Functor.map_comp] at key'
  unfold rightDerivedCompObjHom
  erw [reassoc_of% key']
  exact (comp_inv_app_comp_hom_app (Stacks.DerivedIndexing.rightDerivedIso (F₂ ⋙ G) n) (F₁.obj M) _ _ _ _).symm

end Associativity

section Identity

variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E] [HasDerivedCategory C]
  [HasDerivedCategory E] [EnoughInjectives C]

/-- **The comparison for the identity functor is the identity**: by associativity it is idempotent, and it is
invertible (the ported comparison isomorphism applies, the identity preserving injective objects).
Source: `rightDerivedCompObjHom_assoc`, `rightDerivedCompObjIso_hom_eq_hom`; ported
`Functor.rightAcyclic_obj_of_preservesInjectiveObjects`. -/
theorem rightDerivedCompObjHom_id (G : C ⥤ E) [G.Additive] (M : C) (hM : (𝟭 C).rightAcyclic M) (n : ℕ) :
    rightDerivedCompObjHom (𝟭 C) G M hM n = 𝟙 _ := by
  have : (𝟭 C).PreservesInjectiveObjects := ⟨fun h ↦ h⟩
  have hidem : rightDerivedCompObjHom (𝟭 C) G M hM n =
      rightDerivedCompObjHom (𝟭 C) G M hM n ≫ rightDerivedCompObjHom (𝟭 C) G M hM n :=
    rightDerivedCompObjHom_assoc (𝟭 C) (𝟭 C) G M hM hM hM n
  have : IsIso (rightDerivedCompObjHom (𝟭 C) G M hM n) := by
    rw [← rightDerivedCompObjIso_hom_eq_hom (𝟭 C) G
      (fun I hI ↦ Functor.rightAcyclic_obj_of_preservesInjectiveObjects (𝟭 C) G I hI) M hM n]
    infer_instance
  refine (cancel_epi (rightDerivedCompObjHom (𝟭 C) G M hM n)).1 ?_
  rw [← hidem]
  exact (Category.comp_id _).symm

end Identity

section Sheaves

/-- **Global sections against the inverse image.** For `h : Y ⟶ Z`, global sections over `Z` of the unit
`N ⟶ h_*h^*N` of the inverse image adjunction: `Γ(Z, N) ⟶ Γ(Y, h^*N)`, natural in `N`.
Source: F1 `TopCat.SheafCohomology.pullbackAdjunction` (unit). -/
def sectionsPullbackNat {Y Z : TopCat.{0}} (h : Y ⟶ Z) :
    Stacks.Topology.sectionsFunctor Z ⟶ sheafPullback h ⋙ Stacks.Topology.sectionsFunctor Y where
  app N := (Stacks.Topology.sectionsFunctor Z).map ((TopCat.SheafCohomology.pullbackAdjunction h).unit.app N)
  naturality {N N'} φ := by
    have hh := congrArg (Stacks.Topology.sectionsFunctor Z).map
      ((TopCat.SheafCohomology.pullbackAdjunction h).unit.naturality φ)
    rw [Functor.map_comp, Functor.map_comp] at hh
    exact hh

/-- For a homeomorphism `e`, main's `sectionsIsoPullbackInv e` has `sectionsPullbackNat e.inv` as its forward map.
Source: `ParabolicFibreDerived.sectionsIsoPullbackInv` (definition). -/
theorem sectionsIsoPullbackInv_hom {T Z : TopCat.{0}} (e : T ≅ Z) :
    (ParabolicFibreDerived.sectionsIsoPullbackInv e).hom = sectionsPullbackNat e.inv :=
  rfl

/-- `sectionsPullbackNat` along a composite: `(k ≫ h)` is `h` followed by `k`, through `pullbackCompIso`.
Source: F1 `TopCat.SheafCohomology.pullbackCompIso_unit`. -/
theorem sectionsPullbackNat_comp {W Y Z : TopCat.{0}} (h : Y ⟶ Z) (k : W ⟶ Y) :
    sectionsPullbackNat h ≫ Functor.whiskerLeft (sheafPullback h) (sectionsPullbackNat k) =
      sectionsPullbackNat (k ≫ h) ≫
        Functor.whiskerRight (TopCat.SheafCohomology.pullbackCompIso h k).hom (Stacks.Topology.sectionsFunctor W) := by
  refine NatTrans.ext (funext fun N ↦ ?_)
  exact ((Stacks.Topology.sectionsFunctor Z).map_comp ((TopCat.SheafCohomology.pullbackAdjunction h).unit.app N)
      ((TopCat.SheafCohomology.sheafPushforward h).map
        ((TopCat.SheafCohomology.pullbackAdjunction k).unit.app ((sheafPullback h).obj N)))).symm.trans
    ((congrArg (Stacks.Topology.sectionsFunctor Z).map (TopCat.SheafCohomology.pullbackCompIso_unit h k N)).symm.trans
      ((Stacks.Topology.sectionsFunctor Z).map_comp ((TopCat.SheafCohomology.pullbackAdjunction (k ≫ h)).unit.app N)
        ((TopCat.SheafCohomology.sheafPushforward (k ≫ h)).map ((TopCat.SheafCohomology.pullbackCompIso h k).hom.app N))))

/-- `sectionsPullbackNat` along the identity is the identity, through `pullbackIdIso`.
Source: F1 `TopCat.SheafCohomology.pullbackIdIso_unit`. -/
theorem sectionsPullbackNat_id (Z : TopCat.{0}) :
    sectionsPullbackNat (𝟙 Z) ≫
        Functor.whiskerRight (TopCat.SheafCohomology.pullbackIdIso Z).hom (Stacks.Topology.sectionsFunctor Z) =
      𝟙 (Stacks.Topology.sectionsFunctor Z) := by
  refine NatTrans.ext (funext fun N ↦ ?_)
  exact ((Stacks.Topology.sectionsFunctor Z).map_comp ((TopCat.SheafCohomology.pullbackAdjunction (𝟙 Z)).unit.app N)
      ((TopCat.SheafCohomology.sheafPushforward (𝟙 Z)).map ((TopCat.SheafCohomology.pullbackIdIso Z).hom.app N))).symm.trans
    ((congrArg (Stacks.Topology.sectionsFunctor Z).map (TopCat.SheafCohomology.pullbackIdIso_unit N)).trans
      ((Stacks.Topology.sectionsFunctor Z).map_id N))

/-- **The derived pullback on global sections.** For `h : Y ⟶ Z` and an abelian sheaf `N` on `Z`,
`R^nΓ(Z, N) ⟶ R^nΓ(Y, h^*N)`: the derived map of `sectionsPullbackNat h`, then the comparison for
`h^* ⋙ Γ(Y, -)` (every sheaf is acyclic for the exact functor `h^*`). Source: The Stacks Project (2026
online edition), Tag 05T2 (citation not checked against the text); `rightDerivedCompObjHom`; ported
`Functor.rightAcyclic_of_exact`, `Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteLimits`. -/
def derivedPullback {Y Z : TopCat.{0}} (h : Y ⟶ Z) (N : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) (n : ℕ) :
    ((Stacks.Topology.sectionsFunctor Z).rightDerived n).obj N ⟶
      ((Stacks.Topology.sectionsFunctor Y).rightDerived n).obj ((sheafPullback h).obj N) :=
  (NatTrans.rightDerived (sectionsPullbackNat h) n).app N ≫
    rightDerivedCompObjHom (sheafPullback h) (Stacks.Topology.sectionsFunctor Y) N
      (Functor.rightAcyclic_of_exact _ N) n

/-- **The derived pullback is natural in the sheaf.**
Source: `rightDerivedCompObjHom_naturality_obj`; Mathlib `NatTrans.naturality`. -/
theorem derivedPullback_naturality {Y Z : TopCat.{0}} (h : Y ⟶ Z) {N N' : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}} (u : N ⟶ N') (n : ℕ) :
    ((Stacks.Topology.sectionsFunctor Z).rightDerived n).map u ≫ derivedPullback h N' n =
      derivedPullback h N n ≫ ((Stacks.Topology.sectionsFunctor Y).rightDerived n).map ((sheafPullback h).map u) := by
  unfold derivedPullback
  simp only [Category.assoc]
  rw [reassoc_of% ((NatTrans.rightDerived (sectionsPullbackNat h) n).naturality u),
    rightDerivedCompObjHom_naturality_obj]

/-- **The composition law of the derived pullback.** For `h : Y ⟶ Z` and `k : W ⟶ Y`, `h^♯` followed by `k^♯` is
`(k ≫ h)^♯` followed by `R^nΓ(W, -)` of `pullbackCompIso`.
Source: `rightDerivedCompObjHom_naturality_right`, `rightDerivedCompObjHom_assoc`,
`rightDerivedCompObjHom_naturality_left`, `sectionsPullbackNat_comp`; Mathlib `NatTrans.rightDerived_comp`. -/
theorem derivedPullback_comp {W Y Z : TopCat.{0}} (h : Y ⟶ Z) (k : W ⟶ Y) (N : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) (n : ℕ) :
    derivedPullback h N n ≫ derivedPullback k ((sheafPullback h).obj N) n =
      derivedPullback (k ≫ h) N n ≫
        ((Stacks.Topology.sectionsFunctor W).rightDerived n).map
          ((TopCat.SheafCohomology.pullbackCompIso h k).hom.app N) := by
  have h₁ := rightDerivedCompObjHom_naturality_right (sheafPullback h) (sectionsPullbackNat k) N
    (Functor.rightAcyclic_of_exact _ N) n
  have h₂ := rightDerivedCompObjHom_assoc (sheafPullback h) (sheafPullback k) (Stacks.Topology.sectionsFunctor W) N
    (Functor.rightAcyclic_of_exact _ N) (Functor.rightAcyclic_of_exact _ _) (Functor.rightAcyclic_of_exact _ N) n
  have h₃ := rightDerivedCompObjHom_naturality_left (TopCat.SheafCohomology.pullbackCompIso h k).hom
    (Stacks.Topology.sectionsFunctor W) N (Functor.rightAcyclic_of_exact _ N) (Functor.rightAcyclic_of_exact _ N) n
  have h₄ : (NatTrans.rightDerived (sectionsPullbackNat h) n).app N ≫
      (NatTrans.rightDerived (Functor.whiskerLeft (sheafPullback h) (sectionsPullbackNat k)) n).app N =
      (NatTrans.rightDerived (sectionsPullbackNat (k ≫ h)) n).app N ≫
        (NatTrans.rightDerived (Functor.whiskerRight (TopCat.SheafCohomology.pullbackCompIso h k).hom
          (Stacks.Topology.sectionsFunctor W)) n).app N := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.rightDerived_comp, ← NatTrans.rightDerived_comp,
      sectionsPullbackNat_comp]
  unfold derivedPullback
  simp only [Category.assoc]
  rw [← reassoc_of% h₁, ← h₂, reassoc_of% h₄, h₃]

/-- **The identity law of the derived pullback.** `𝟙^♯` followed by `R^nΓ(Z, -)` of `pullbackIdIso` is the identity.
Source: `rightDerivedCompObjHom_naturality_left`, `rightDerivedCompObjHom_id`, `sectionsPullbackNat_id`; Mathlib
`NatTrans.rightDerived_comp`, `NatTrans.rightDerived_id`. -/
theorem derivedPullback_id (Z : TopCat.{0}) (N : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) (n : ℕ) :
    derivedPullback (𝟙 Z) N n ≫
        ((Stacks.Topology.sectionsFunctor Z).rightDerived n).map ((TopCat.SheafCohomology.pullbackIdIso Z).hom.app N) =
      𝟙 _ := by
  have h₃ := rightDerivedCompObjHom_naturality_left (TopCat.SheafCohomology.pullbackIdIso Z).hom
    (Stacks.Topology.sectionsFunctor Z) N (Functor.rightAcyclic_of_exact _ N) (Functor.rightAcyclic_of_exact _ N) n
  rw [rightDerivedCompObjHom_id, Category.comp_id] at h₃
  have h₄ : (NatTrans.rightDerived (sectionsPullbackNat (𝟙 Z)) n).app N ≫
      (NatTrans.rightDerived (Functor.whiskerRight (TopCat.SheafCohomology.pullbackIdIso Z).hom
        (Stacks.Topology.sectionsFunctor Z)) n).app N = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← NatTrans.rightDerived_comp, sectionsPullbackNat_id]
    exact congrArg (fun t ↦ NatTrans.app t N) (NatTrans.rightDerived_id (Stacks.Topology.sectionsFunctor Z) n)
  unfold derivedPullback
  rw [Category.assoc, ← h₃]
  exact h₄

end Sheaves

end HodgeLean.Foundations.Library.SheafLocalSystem.TubePullbackDerived
