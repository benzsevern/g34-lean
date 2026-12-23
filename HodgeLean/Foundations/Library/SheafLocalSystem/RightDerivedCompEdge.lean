module

public import HodgeLean.Ported.Stacks.StacksFrontier.Homology.DerivedIndexing.Composite
public import HodgeLean.Ported.Stacks.StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.LerayDegreewise

/-!
# The degreewise Leray comparison is inverse to the edge morphism (natcomp unit N3a)

Let `F : 𝒜 ⥤ ℬ` and `G : ℬ ⥤ 𝒞` be additive functors between abelian categories, `𝒜` and `ℬ`
with enough injectives, `F` preserving injective objects and carrying injectives to `G`-acyclic
objects. For an `F`-acyclic object `M`, the ported degreewise comparison
`Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n :
R^n(G ∘ F)(M) ≅ R^nG(F M)` is built in the bounded below derived category, while the ported edge
morphism `Stacks.Cohomology.RightDerivedEdge.edge F G n : R^nG(F M) ⟶ R^n(G ∘ F)(M)` is built
from injective resolutions. `rightDerivedCompObjIsoEdge` says that the first, followed by the
second, is the identity: so the edge morphism is the inverse of the comparison
(`edge_app_eq_rightDerivedCompObjIso_inv`), and every statement about the comparison can be
read on resolutions through `Stacks.Cohomology.RightDerivedEdge.edge_app_eq`.

The proof reads the comparison through the ported identification of the two indexings of the
right derived functors with the derived-category edge morphism
(`Stacks.DerivedIndexing.edge_comp_rightDerivedIso`, ported here from Stacks `c496df0`
`StacksFrontier/Homology/DerivedIndexing/Composite.lean`), and cancels the remaining
single-complex identifications (`rightDerivedFunctorPlusSingleObjIso_hom_comp_unitSingle`).

Consumers: units N3b and N3c
(`HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedSectionsDerivedMap`). Scope: general
homological algebra, no topology and no G34 term. No choice beyond the ported constructions'
structural ones (`injectiveResolution`, `Functor.preimage`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w'' v v' v'' u u' u''

namespace HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedCompEdge

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Helpers

variable {𝒞 : Type u} [Category.{v} 𝒞] {𝒟 : Type u'} [Category.{v'} 𝒟]

/-- Cancelling an isomorphism in the middle of a composite, over variable objects (so that it can be
applied by `exact` where the objects of interest are only definitionally equal).
Source: `CategoryTheory.Iso.inv_hom_id_assoc`. -/
theorem comp_inv_comp_hom_comp {X₀ X₁ X₂ X Y Z : 𝒞} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ Y)
    (i : X ≅ Y) (r : Y ⟶ Z) : (a ≫ b ≫ c ≫ i.inv) ≫ i.hom ≫ r = a ≫ b ≫ c ≫ r := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- A functor carries a composite equal to an identity to a composite equal to an identity, over
variable objects. Source: `CategoryTheory.Functor.map_comp`, `CategoryTheory.Functor.map_id`. -/
theorem map_comp_eq_id_of_comp_eq_id (H : 𝒟 ⥤ 𝒞) {X Y : 𝒟} (p : X ⟶ Y) (q : Y ⟶ X)
    (h : p ≫ q = 𝟙 X) : H.map p ≫ H.map q = 𝟙 (H.obj X) := by
  rw [← H.map_comp, h, H.map_id]

/-- The four-fold version of `map_comp_eq_id_of_comp_eq_id`.
Source: `CategoryTheory.Functor.map_comp`, `CategoryTheory.Functor.map_id`. -/
theorem map_comp₄_eq_id (H : 𝒟 ⥤ 𝒞) {X₀ X₁ X₂ X₃ : 𝒟} (p : X₀ ⟶ X₁) (q : X₁ ⟶ X₂)
    (s : X₂ ⟶ X₃) (t : X₃ ⟶ X₀) (h : p ≫ q ≫ s ≫ t = 𝟙 X₀) :
    H.map p ≫ H.map q ≫ H.map s ≫ H.map t = 𝟙 (H.obj X₀) := by
  rw [← H.map_comp, ← H.map_comp, ← H.map_comp, h, H.map_id]

/-- Two cancelling pairs nested in a four-fold composite, over variable objects.
Source: `CategoryTheory.Category.assoc`. -/
theorem comp₄_eq_id {X Y Z : 𝒞} (u : X ⟶ Y) (p : Y ⟶ Z) (q : Z ⟶ Y) (v : Y ⟶ X)
    (hpq : p ≫ q = 𝟙 Y) (huv : u ≫ v = 𝟙 X) : u ≫ p ≫ q ≫ v = 𝟙 X := by
  rw [reassoc_of% hpq, huv]

/-- Postcomposing with an endomorphism equal to the identity, over variable objects.
Source: `CategoryTheory.Category.comp_id`. -/
theorem comp_eq_self_of_eq_id {X Y : 𝒞} (a : X ⟶ Y) (k : Y ⟶ Y) (h : k = 𝟙 Y) : a ≫ k = a := by
  rw [h, Category.comp_id]

/-- An isomorphism cancelled between two mutually inverse maps, over variable objects.
Source: `CategoryTheory.Iso.inv_hom_id_assoc`. -/
theorem comp_inv_hom_comp_eq_id {X Y Z : 𝒞} (a : X ⟶ Y) (j : Z ≅ Y) (b : Y ⟶ X)
    (h : a ≫ b = 𝟙 X) : a ≫ j.inv ≫ j.hom ≫ b = 𝟙 X := by
  rw [Iso.inv_hom_id_assoc, h]

end Helpers


section Single

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{w''} D] (F : C ⥤ D) [F.Additive]

/-- The two identifications of `F(M[0])` with `(F M)[0]` in `D⁺(ℬ)` used by the ported
constructions agree: the class of `HomologicalComplex.singleMapHomologicalComplex` (as in
`Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso`) followed by the
identification of the single functors is the inverse of
`CategoryTheory.Functor.mapSingleFunctorCompQhIso`.
Source: ported Stacks `c496df0` `Stacks.DerivedIndexing.ι_map_mapSingleFunctorCompQhIso_inv_app`,
`Stacks.DerivedIndexing.ι_map_singleFunctorPlusIsoCompQh_inv_app`. -/
theorem plusQh_map_singleObjIso_comp (M : C) :
    DerivedCategory.Plus.Qh.map
        (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F 0 M).hom ≫
      (Functor.singleFunctorPlusIsoCompQh (A := D) 0).inv.app (F.obj M) ≫
        (Functor.mapSingleFunctorCompQhIso F).inv.app M = 𝟙 _ := by
  apply DerivedCategory.Plus.ι.map_injective
  have hι : (HomotopyCategory.Plus.ι D).map
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F 0 M).hom =
        (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M) :=
    (HomotopyCategory.Plus.ι D).map_preimage _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
    Stacks.DerivedIndexing.ι_map_Plus_Qh_map,
    Stacks.DerivedIndexing.ι_map_singleFunctorPlusIsoCompQh_inv_app,
    Stacks.DerivedIndexing.ι_map_mapSingleFunctorCompQhIso_inv_app, hι]
  have h₀ := Iso.hom_inv_id_app
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0) M
  have h₁ := map_comp_eq_id_of_comp_eq_id (HomotopyCategory.quotient D (ComplexShape.up ℤ)) _ _ h₀
  have h₂ := map_comp_eq_id_of_comp_eq_id (DerivedCategory.Qh (C := D)) _ _ h₁
  exact comp_inv_hom_comp_eq_id _ ((DerivedCategory.singleFunctorIsoCompQh D 0).app (F.obj M)) _ h₂

variable [HasDerivedCategory.{w''} C] [EnoughInjectives C]

/-- For an `F`-acyclic object `M`, the ported identification `RF(M[0]) ≅ (F M)[0]` is inverse to
the canonical map `(F M)[0] ⟶ RF(M[0])` of the ported edge identification.
Source: ported Stacks `c496df0` `Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso`
and `Stacks.DerivedIndexing.rightDerivedPlusUnitSingle` (both built from the unit of `RF` at
`M[0]`); `plusQh_map_singleObjIso_comp`. -/
theorem rightDerivedFunctorPlusSingleObjIso_hom_comp_unitSingle (M : C) (hM : F.rightAcyclic M) :
    (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom ≫
      (Stacks.DerivedIndexing.rightDerivedPlusUnitSingle F).app M = 𝟙 _ := by
  have hB := plusQh_map_singleObjIso_comp F M
  change _ ≫ ((Functor.mapSingleFunctorCompQhIso F).inv.app M ≫
      F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj M) ≫
        F.rightDerivedFunctorPlus.map
          ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).inv.app M)) = _
  simp only [Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso,
    Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv, Iso.app_hom, Iso.app_inv,
    Category.assoc]
  rw [reassoc_of% hB, IsIso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app]
  exact F.rightDerivedFunctorPlus.map_id _

end Single

section Edge

variable {C : Type u} {D : Type u'} {E : Type u''}
  [Category.{v} C] [Category.{v'} D] [Category.{v''} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w} D] [HasDerivedCategory.{w''} E]
  [EnoughInjectives C] [EnoughInjectives D]

/-- **N3a (Leray vs resolution).** For `F` preserving injective objects and carrying them to `G`-acyclic
objects, and `M` acyclic for `F`, the degreewise comparison `R^n(G ∘ F)(M) ≅ R^nG(F M)` of the ported
Leray layer, followed by the edge morphism `R^nG(F M) ⟶ R^n(G ∘ F)(M)`, is the identity. Source: The
Stacks Project (2026 online edition), Lemma 13.22.2 (Tag 015M, the Grothendieck spectral sequence: its
degenerate case and its edge map; citation not checked against the text); ported Stacks `c496df0`
`Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`, `Stacks.Cohomology.RightDerivedEdge.edge`. -/
def RightDerivedCompObjIsoEdge (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [F.PreservesInjectiveObjects] : Prop :=
  ∀ (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) (M : C) (hM : F.rightAcyclic M) (n : ℕ),
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n).hom ≫
        (Stacks.Cohomology.RightDerivedEdge.edge F G n).app M = 𝟙 _

/-- The comparison isomorphism of the ported Leray layer and the ported composition isomorphism
of the edge identification have the same forward map (both descend the same transformation
along the unit of `R(G ∘ F)`).
Source: ported Stacks `c496df0` `Stacks.Cohomology.DerivedPushforwardSections.compIso`,
`Stacks.DerivedIndexing.rightDerivedPlusCompIso`. -/
theorem compIso_hom_eq_rightDerivedPlusCompIso_hom (F : C ⥤ D) (G : D ⥤ E) [F.Additive]
    [G.Additive] [F.PreservesInjectiveObjects]
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) :
    (Stacks.Cohomology.DerivedPushforwardSections.compIso F G hFG).hom =
      (Stacks.DerivedIndexing.rightDerivedPlusCompIso F G).hom :=
  rfl

/-- **N3a holds** for every such pair of functors.
Source: `Stacks.DerivedIndexing.edge_comp_rightDerivedIso` (ported Stacks `c496df0`),
`rightDerivedFunctorPlusSingleObjIso_hom_comp_unitSingle`,
`compIso_hom_eq_rightDerivedPlusCompIso_hom`. -/
theorem rightDerivedCompObjIsoEdge (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [F.PreservesInjectiveObjects] : RightDerivedCompObjIsoEdge F G := by
  intro hFG M hM n
  have hA := rightDerivedFunctorPlusSingleObjIso_hom_comp_unitSingle F M hM
  have hC := compIso_hom_eq_rightDerivedPlusCompIso_hom F G hFG
  have hA' : G.rightDerivedFunctorPlus.map
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom ≫
      G.rightDerivedFunctorPlus.map ((Stacks.DerivedIndexing.rightDerivedPlusUnitSingle F).app M) =
        𝟙 _ :=
    map_comp_eq_id_of_comp_eq_id G.rightDerivedFunctorPlus _ _ hA
  have huv : (Stacks.Cohomology.DerivedPushforwardSections.compIso F G hFG).hom.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj M) ≫
      (Stacks.DerivedIndexing.rightDerivedPlusCompIso F G).inv.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj M) = 𝟙 _ := by
    rw [hC]
    exact Iso.hom_inv_id_app _ _
  have hin := comp₄_eq_id _ _ _ _ hA' huv
  have hH := map_comp₄_eq_id (DerivedCategory.Plus.homologyFunctor E (n : ℤ)) _ _ _ _ hin
  refine (cancel_mono ((Stacks.DerivedIndexing.rightDerivedIso (F ⋙ G) n).hom.app M)).1 ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun z => (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM
    n).hom ≫ z) (Stacks.DerivedIndexing.edge_comp_rightDerivedIso F G n M)).trans ?_
  refine (comp_inv_comp_hom_comp _ _ _ ((Stacks.DerivedIndexing.rightDerivedIso G n).app (F.obj M))
    ((Stacks.DerivedIndexing.rightDerivedPlusEdge F G (n : ℤ)).app M)).trans ?_
  exact (comp_eq_self_of_eq_id _ _ hH).trans (Category.id_comp _).symm

/-- The edge morphism at an `F`-acyclic object is the inverse of the degreewise comparison
(N3a, inverse form).
Source: `rightDerivedCompObjIsoEdge`. -/
theorem edge_app_eq_rightDerivedCompObjIso_inv (F : C ⥤ D) (G : D ⥤ E) [F.Additive]
    [G.Additive] [F.PreservesInjectiveObjects]
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) (M : C) (hM : F.rightAcyclic M)
    (n : ℕ) :
    (Stacks.Cohomology.RightDerivedEdge.edge F G n).app M =
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n).inv :=
  ((Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n).hom_comp_eq_id).1
    (rightDerivedCompObjIsoEdge F G hFG M hM n)

end Edge

end HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedCompEdge

end
