module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeDeck
public import HodgeLean.Foundations.Library.HigherDirectImage.FiniteFibres
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.AbelianBaseChangeMap
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Modules.PullbackUnderlyingSheaf

@[expose] public section

/-!
# Degree-zero inputs of the fibre deck identity

Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` and its proof, l.466–473
(checked against source, for the deck action motivating this degree-zero comparison).

Let `f : X ⟶ Y` be a continuous map, `d : X ≅ X` a homeomorphism over `Y`, `y : Y`, `i : f⁻¹(y) ⟶ X` the inclusion of
the fibre and `d_y = fibreSelfMap d hd y`. This file collects the degree-zero facts that the derived fibre deck identity
reads:

* `fibreBaseChange d hd y : d_* ⋙ i⁻¹ ⟶ i⁻¹ ⋙ (d_y)_*`, the ported base change map `abelianSheafBaseChange` of the square
  `i ≫ d = d_y ≫ i`, and its value on the section of `i⁻¹(d_* F)` induced by a section of `F`
  (`fibreBaseChange_app_ambientSection`);
* the compatibility of F1's degree-zero comparison `stalkToFiberSections` with `d ≫ f = f` and the base change map
  (`stalkToFiberSections_deck`, step (5b));
* the base change map on a constant sheaf (`fibreBaseChange_constant`, step (5c));
* `d_y` as an isomorphism of the fibre (`fibreSelfIso`), and the vanishing of the higher direct images along a
  homeomorphism for every abelian sheaf (`isZero_rightDerived_pushforward_of_iso`);
* two transport lemmas for `eqToHom` of functors through the right derived functors and through the ported
  `rightDerivedPostcomposeIso`, and the naturality in the sheaf of F1's degenerate Leray isomorphism.

Consumer: `FibreDeckIdentityProof` (the derived fibre deck identity for every proper separated map).
Scope: general sheaf theory on topological spaces, abelian-group coefficients; no G34 term.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.FibreDeckBaseChange

/-! ### `eqToHom` of functors through right derived functors -/

section EqToHom

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C]

/-- The right derived transformation of `eqToHom` of an equality of functors is `eqToHom` on objects.
Source: Mathlib `NatTrans.rightDerived_id`, `CategoryTheory.eqToHom_refl`. -/
theorem rightDerived_eqToHom_app {G G' : C ⥤ D} [G.Additive] [G'.Additive] (h : G = G') (n : ℕ) (M : C)
    (hobj : (G.rightDerived n).obj M = (G'.rightDerived n).obj M) :
    (NatTrans.rightDerived (eqToHom h) n).app M = eqToHom hobj := by
  subst h
  rw [eqToHom_refl, NatTrans.rightDerived_id, eqToHom_refl, NatTrans.id_app]

/-- The ported `rightDerivedPostcomposeIso` is compatible with `eqToHom` of an equality of functors.
Source: ported `Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso`; Mathlib
`NatTrans.rightDerived_id`, `Functor.whiskerRight_id'`. -/
theorem rightDerivedPostcomposeIso_hom_app_eqToHom {G G' : C ⥤ D} [G.Additive] [G'.Additive] (h : G = G')
    (S : D ⥤ E) [S.Additive] [S.PreservesHomology] (n : ℕ) (M : C)
    (hobj : (G.rightDerived n).obj M = (G'.rightDerived n).obj M) :
    S.map (eqToHom hobj) ≫
        (Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso (F := G') S n).hom.app M =
      (Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso (F := G) S n).hom.app M ≫
        (NatTrans.rightDerived (Functor.whiskerRight (eqToHom h) S) n).app M := by
  subst h
  rw [eqToHom_refl, S.map_id, Category.id_comp, eqToHom_refl, Functor.whiskerRight_id', NatTrans.rightDerived_id,
    NatTrans.id_app, Category.comp_id]

end EqToHom

/-! ### Homeomorphisms have no higher direct images -/

section Acyclic

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- **The higher direct images along a homeomorphism vanish**, for every abelian sheaf: a homeomorphism is proper,
injective (so separated) and has finite fibres.
Source: C5 `HigherDirectImage.isZero_higherDirectImage_of_finite_fibres`; Mathlib `Homeomorph.isProperMap`,
`Function.Injective.isSeparatedMap`, `Set.Finite.preimage`. -/
theorem isZero_rightDerived_pushforward_of_iso {A B : TopCat.{0}} (e : A ≅ B)
    (F : Sheaf (Opens.grothendieckTopology A) AddCommGrpCat.{0}) (p : ℕ) (hp : 0 < p) :
    IsZero (((Stacks.Topology.pushforwardSheafFunctor e.hom).rightDerived p).obj F) := by
  have hinj : Function.Injective (e.hom : A → B) := (TopCat.homeoOfIso e).injective
  have hprop : IsProperMap (e.hom : A → B) := (TopCat.homeoOfIso e).isProperMap
  exact HodgeLean.Foundations.Library.HigherDirectImage.isZero_higherDirectImage_of_finite_fibres e.hom hprop
    hinj.isSeparatedMap (fun b ↦ (Set.finite_singleton b).preimage hinj.injOn) F p hp

/-- The restriction `d_y` of a homeomorphism `d` of `X` over `Y` to the fibre over `y`, as an isomorphism, with inverse
the restriction of `d⁻¹`.
Source: `ProperBaseChangeDeck.fibreSelfMap`; Mathlib `CategoryTheory.Iso.hom_inv_id`. -/
def fibreSelfIso {X Y : TopCat.{0}} {f : X ⟶ Y} (d : X ≅ X) (hd : d.hom ≫ f = f) (y : Y) :
    TopCat.of (ProperBaseChange.fiber f y) ≅ TopCat.of (ProperBaseChange.fiber f y) where
  hom := ProperBaseChangeDeck.fibreSelfMap d.hom hd y
  inv := ProperBaseChangeDeck.fibreSelfMap d.inv ((Iso.inv_comp_eq d).2 hd.symm) y
  hom_inv_id := by
    ext x
    exact ConcreteCategory.congr_hom d.hom_inv_id x.1
  inv_hom_id := by
    ext x
    exact ConcreteCategory.congr_hom d.inv_hom_id x.1

/-- The higher direct images along `d_y` vanish for every abelian sheaf on the fibre.
Source: `isZero_rightDerived_pushforward_of_iso` at `fibreSelfIso`. -/
theorem isZero_rightDerived_fibreSelfMap {X Y : TopCat.{0}} {f : X ⟶ Y} (d : X ≅ X) (hd : d.hom ≫ f = f) (y : Y)
    (G : Sheaf (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) AddCommGrpCat.{0}) (p : ℕ)
    (hp : 0 < p) :
    IsZero (((Stacks.Topology.pushforwardSheafFunctor
      (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).rightDerived p).obj G) :=
  isZero_rightDerived_pushforward_of_iso (fibreSelfIso d hd y) G p hp

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives C] [EnoughInjectives D]

/-- A composite `P ⋙ Q` of left exact functors is right acyclic at `M` when `P` is right acyclic at `M` and `Q` at
`P M` (with `Q` acyclic on `P` of injectives): `R^p(Q ∘ P)(M) ≅ R^pQ(P M)` (the ported Leray comparison).
Source: ported `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso` and
`rightAcyclic_iff_isZero_rightDerived`. -/
theorem rightAcyclic_comp_of_rightAcyclic (P : C ⥤ D) (Q : D ⥤ E) [P.Additive] [Q.Additive]
    [PreservesFiniteLimits Q] [PreservesFiniteLimits (P ⋙ Q)]
    (hPQ : ∀ I : C, Injective I → Q.rightAcyclic (P.obj I)) (M : C) (hM : P.rightAcyclic M)
    (hQ : Q.rightAcyclic (P.obj M)) : (P ⋙ Q).rightAcyclic M := by
  rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived] at hQ ⊢
  exact fun p hp ↦ (hQ p hp).of_iso (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso P Q hPQ M hM p)

end Acyclic

section Sections

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Global sections are right acyclic at `e_* G` when they are at `G` and `e` has no higher direct images at `G`
(F1's degenerate Leray isomorphism).
Source: F1 `ProperBaseChange.rightDerivedSectionsIsoOfIsZero`; ported `rightAcyclic_iff_isZero_rightDerived`. -/
theorem rightAcyclic_sections_pushforward_of_isZero {A B : TopCat.{0}} (e : A ⟶ B)
    (G : Sheaf (Opens.grothendieckTopology A) AddCommGrpCat.{0})
    (hG : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor e).rightDerived p).obj G))
    (hΓ : (Stacks.Topology.sectionsFunctor A).rightAcyclic G) :
    (Stacks.Topology.sectionsFunctor B).rightAcyclic ((Stacks.Topology.pushforwardSheafFunctor e).obj G) := by
  rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived] at hΓ ⊢
  exact fun p hp ↦ (hΓ p hp).of_iso (ProperBaseChange.rightDerivedSectionsIsoOfIsZero e G hG p).symm

/-- `e_* ⋙ Γ(B, -)` is right acyclic wherever `Γ(A, -)` is: the two functors agree (`pushforwardCompSectionsIso`).
Source: F1 `ProperBaseChange.pushforwardCompSectionsIso`; ported `CechDelta.rightDerivedIsoOfIso`. -/
theorem rightAcyclic_pushforward_comp_sections {A B : TopCat.{0}} (e : A ⟶ B)
    (G : Sheaf (Opens.grothendieckTopology A) AddCommGrpCat.{0})
    (hΓ : (Stacks.Topology.sectionsFunctor A).rightAcyclic G) :
    (Stacks.Topology.pushforwardSheafFunctor e ⋙ Stacks.Topology.sectionsFunctor B).rightAcyclic G := by
  rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived] at hΓ ⊢
  exact fun p hp ↦ (hΓ p hp).of_iso
    ((Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso (ProperBaseChange.pushforwardCompSectionsIso e) p).app G)

/-- **F1's degenerate Leray isomorphism is natural in the sheaf.**
Source: F1 `ProperBaseChange.rightDerivedSectionsIsoOfIsZero`; `ProperBaseChangeNaturality.rightDerivedCompObjIso_hom_naturality`. -/
theorem rightDerivedSectionsIsoOfIsZero_hom_naturality {A B : TopCat.{0}} (e : A ⟶ B)
    {G G' : Sheaf (Opens.grothendieckTopology A) AddCommGrpCat.{0}} (u : G ⟶ G')
    (hG : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor e).rightDerived p).obj G))
    (hG' : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor e).rightDerived p).obj G')) (n : ℕ) :
    (ProperBaseChange.rightDerivedSectionsIsoOfIsZero e G hG n).hom ≫
        ((Stacks.Topology.sectionsFunctor B).rightDerived n).map ((Stacks.Topology.pushforwardSheafFunctor e).map u) =
      ((Stacks.Topology.sectionsFunctor A).rightDerived n).map u ≫
        (ProperBaseChange.rightDerivedSectionsIsoOfIsZero e G' hG' n).hom := by
  unfold ProperBaseChange.rightDerivedSectionsIsoOfIsZero
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [← ProperBaseChangeNaturality.rightDerivedCompObjIso_hom_naturality, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _)
    ((Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso (ProperBaseChange.pushforwardCompSectionsIso e) n).inv.naturality
      u).symm

end Sections

/-! ### The base change map of the fibre square -/

section BaseChange

variable {X Y : TopCat.{0}} {f : X ⟶ Y} (d : X ≅ X) (hd : d.hom ≫ f = f) (y : Y)

/-- The square `i ≫ d = d_y ≫ i` of the fibre inclusion.
Source: `ProperBaseChangeDeck.fibreSelfMap` (definition). -/
theorem fibreInclusion_comm :
    Stacks.subsetInclusion X (ProperBaseChange.fiber f y) ≫ d.hom =
      ProperBaseChangeDeck.fibreSelfMap d.hom hd y ≫ Stacks.subsetInclusion X (ProperBaseChange.fiber f y) :=
  rfl

/-- **The base change map of the fibre square**, `d_* ⋙ i⁻¹ ⟶ i⁻¹ ⋙ (d_y)_*`: the ported `abelianSheafBaseChange`
of `i ≫ d = d_y ≫ i`.
Source: ported `Stacks.Cohomology.BaseChange.abelianSheafBaseChange` (The Stacks Project (2026 online edition),
Tag 02N6, the base change map; citation not checked against the text). -/
def fibreBaseChange :
    Stacks.Topology.pushforwardSheafFunctor d.hom ⋙ Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y) ⟶
      Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y) ⋙
        Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y) :=
  Stacks.Cohomology.BaseChange.abelianSheafBaseChange d.hom (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)
    (Stacks.subsetInclusion X (ProperBaseChange.fiber f y)) (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))
    (fibreInclusion_comm d hd y)

/-- `eqToIso` of an equality of maps, through the direct image, is restriction along the equality of inverse images.
Source: Mathlib `CategoryTheory.eqToIso_refl`, `CategoryTheory.Functor.map_id`. -/
theorem pushforward_eqToIso_hom_app_hom_app {A B : TopCat.{0}} {g₁ g₂ : A ⟶ B} (hg : g₁ = g₂)
    (G : TopCat.Sheaf AddCommGrpCat.{0} A) (U : Opens B) :
    ((eqToIso (congrArg (TopCat.Sheaf.pushforward AddCommGrpCat.{0}) hg)).hom.app G).hom.app (op U) =
      G.presheaf.map (eqToHom (by rw [hg]) : (Opens.map g₂).obj U ⟶ (Opens.map g₁).obj U).op := by
  subst hg
  simp

/-- `eqToHom` between direct images along equal maps is restriction along the equality of inverse images.
Source: Mathlib `CategoryTheory.eqToHom_refl`, `CategoryTheory.Functor.map_id`. -/
theorem pushforward_eqToHom_hom_app {A B : TopCat.{0}} {g₁ g₂ : A ⟶ B} (hg : g₁ = g₂)
    (G : Sheaf (Opens.grothendieckTopology A) AddCommGrpCat.{0})
    (h : (Stacks.Topology.pushforwardSheafFunctor g₁).obj G = (Stacks.Topology.pushforwardSheafFunctor g₂).obj G)
    (U : Opens B) :
    (eqToHom h).hom.app (op U) =
      G.obj.map (eqToHom (by rw [hg]) : (Opens.map g₂).obj U ⟶ (Opens.map g₁).obj U).op := by
  subst hg
  simp

/-- **The base change map on induced sections.** On the section of `i⁻¹(d_* F)` over `W` induced by a section `t` of
`F` over `d⁻¹(U)`, the base change map gives the section of `i⁻¹ F` over `d_y⁻¹(W)` induced by `t`.
Source: ported `Stacks.Cohomology.BaseChange.abelianSheafBaseChange_hom_app_unit`, `Stacks.Topology.ambientSection_eq`;
`pushforward_eqToIso_hom_app_hom_app`. -/
theorem fibreBaseChange_app_ambientSection (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    {U : Opens X} {W : Opens (TopCat.of (ProperBaseChange.fiber f y))}
    (h : W ≤ (Opens.map (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).obj U)
    (h' : (Opens.map (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).obj W ≤
      (Opens.map (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).obj ((Opens.map d.hom).obj U))
    (t : ToType (F.obj.obj (op ((Opens.map d.hom).obj U)))) :
    ((fibreBaseChange d hd y).app F).hom.app (op W)
        (Stacks.Topology.ambientSection (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))
          ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj F) h t) =
      Stacks.Topology.ambientSection (Stacks.subsetInclusion X (ProperBaseChange.fiber f y)) F h' t := by
  have e1 := (ConcreteCategory.congr_hom (Stacks.Topology.ambientSection_eq
    (Stacks.subsetInclusion X (ProperBaseChange.fiber f y)) ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj F)
      h) t).trans (ConcreteCategory.comp_apply _ _ t)
  have e5 := (ConcreteCategory.congr_hom (Stacks.Topology.ambientSection_eq
    (Stacks.subsetInclusion X (ProperBaseChange.fiber f y)) F h') t).trans (ConcreteCategory.comp_apply _ _ t)
  have hu := ConcreteCategory.congr_hom (Stacks.Cohomology.BaseChange.abelianSheafBaseChange_hom_app_unit d.hom
    (ProperBaseChangeDeck.fibreSelfMap d.hom hd y) (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))
    (Stacks.subsetInclusion X (ProperBaseChange.fiber f y)) (fibreInclusion_comm d hd y) F U) t
  have hu' := (ConcreteCategory.comp_apply _ _ t).symm.trans (hu.trans (ConcreteCategory.comp_apply _ _ t))
  rw [pushforward_eqToIso_hom_app_hom_app (fibreInclusion_comm d hd y)] at hu'
  have hn := ConcreteCategory.congr_hom (((fibreBaseChange d hd y).app F).hom.naturality (homOfLE h).op)
    (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
      (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).unit.app
        ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj F)).hom.app (op U) t)
  have hn' := (ConcreteCategory.comp_apply _ _ _).symm.trans (hn.trans (ConcreteCategory.comp_apply _ _ _))
  refine (congrArg _ e1).trans (hn'.trans ((congrArg _ hu').trans (Eq.trans ?_ e5.symm)))
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom
    ((((TopCat.Sheaf.pullback AddCommGrpCat.{0}
      (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).obj F).presheaf.map_comp _ _).symm.trans
        (congrArg _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))) _)

/-- **Step (5b): F1's degree-zero comparison and the deck.** For `d ≫ f = f`, the stalk at `y` of `eqToHom` of
`d_* ⋙ f_* = f_*`, followed by F1's comparison `(f_* G)_y ⟶ Γ(f⁻¹(y), G|)`, is F1's comparison at `d_* G` followed by
the base change map on global sections of the fibre.
Source: ported `Stacks.Topology.fiberStalkSectionsMap_germ`, `ambientSection_map_apply`; Mathlib
`TopCat.Presheaf.stalk_hom_ext`, `TopCat.Presheaf.stalkFunctor_map_germ_apply`; `fibreBaseChange_app_ambientSection`. -/
theorem stalkToFiberSections_deck (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (h : (Stacks.Topology.pushforwardSheafFunctor d.hom ⋙ Stacks.Topology.pushforwardSheafFunctor f).obj G =
      (Stacks.Topology.pushforwardSheafFunctor f).obj G) :
    (Stacks.Topology.sheafStalkFunctor y).map (eqToHom h) ≫ (ProperBaseChange.stalkToFiberSections f y).app G =
      (ProperBaseChange.stalkToFiberSections f y).app ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj G) ≫
        (Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).map
          ((fibreBaseChange d hd y).app G) := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hy ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have hE : (eqToHom h).hom.app (op V) = G.obj.map (eqToHom (by rw [hd]) :
      (Opens.map f).obj V ⟶ (Opens.map (d.hom ≫ f)).obj V).op :=
    pushforward_eqToHom_hom_app hd G h V
  refine (ConcreteCategory.comp_apply _ _ s).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ s).symm
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm
  refine (congrArg (Stacks.Topology.fiberStalkSectionsMap f y G)
    (TopCat.Presheaf.stalkFunctor_map_germ_apply V y hy
      ((sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).map (eqToHom h)) s)).trans ?_
  refine (Stacks.Topology.fiberStalkSectionsMap_germ f y G V hy _).trans ?_
  refine Eq.trans ?_ (congrArg (((fibreBaseChange d hd y).app G).hom.app (op ⊤))
    (Stacks.Topology.fiberStalkSectionsMap_germ f y ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj G) V hy
      s)).symm
  refine Eq.trans ?_ (fibreBaseChange_app_ambientSection d hd y G
    (U := ((Stacks.Topology.preimageNeighborhoodFunctor f y).obj (op ⟨V, hy⟩)).unop.obj) (W := ⊤)
    (Stacks.Topology.top_le_map_openNhdsSet _) (fun z _ ↦ ?_) s).symm
  · refine (congrArg _ (ConcreteCategory.congr_hom hE s)).trans ?_
    exact Stacks.Topology.ambientSection_map_apply _ G _ _ _ s
  · exact (congrArg (· ∈ V) ((ConcreteCategory.congr_hom hd z.1).trans
      (show (f.hom : X → Y) z.1 = y from z.2))).mpr hy

/-- On global sections of the fibre, `M ⟶ Γ(M_Z) ⟶ Γ(i⁻¹ M_X)` (through `κ : M_Z ≅ i⁻¹ M_X`) is
`M ⟶ Γ(M_X) ⟶ Γ(i_* i⁻¹ M_X)` (the unit of `i⁻¹ ⊣ i_*`).
Source: ported `TopCat.SheafCohomology.constantSheafIsoPullback_unit`. -/
theorem constantSheafIsoPullback_unit_fibre (M : AddCommGrpCat.{0}) :
    (TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of (ProperBaseChange.fiber f y))).unit.app M ≫
        ((sheafSections (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) AddCommGrpCat.{0}).obj
          (op ⊤)).map ((TopCat.SheafCohomology.constantSheafIsoPullback
            (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).hom.app M) =
      (TopCat.SheafCohomology.constantSheafAdjunction X).unit.app M ≫
        ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤)).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
            (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).unit.app
              ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) :=
  TopCat.SheafCohomology.constantSheafIsoPullback_unit _ M

/-- `constantPushforwardMap e M` on global sections, after the unit of the constant sheaf adjunction: restriction of
the constant section from `⊤` to `e⁻¹(⊤)`.
Source: C8 `HigherDirectImage.constantPushforwardMap` (definition); Mathlib `Adjunction.homEquiv_unit`. -/
theorem constantPushforwardMap_unit {A : TopCat.{0}} (e : A ⟶ A) (M : AddCommGrpCat.{0}) :
    (TopCat.SheafCohomology.constantSheafAdjunction A).unit.app M ≫
        ((sheafSections (Opens.grothendieckTopology A) AddCommGrpCat.{0}).obj (op ⊤)).map
          (HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap e M) =
      (TopCat.SheafCohomology.constantSheafAdjunction A).unit.app M ≫
        ((constantSheaf (Opens.grothendieckTopology A) AddCommGrpCat.{0}).obj M).obj.map
          (homOfLE (le_top : (Opens.map e).obj ⊤ ≤ ⊤)).op := by
  exact ((TopCat.SheafCohomology.constantSheafAdjunction A).homEquiv_unit _ _ _).symm.trans
    (((TopCat.SheafCohomology.constantSheafAdjunction A).homEquiv _ _).apply_symm_apply _)

/-- **Step (5c): the base change map on a constant sheaf.** The restriction to the fibre of
`constantPushforwardMap d M : M_X ⟶ d_* M_X`, followed by the base change map, is `constantPushforwardMap d_y M`
read through `κ : M_Z ≅ i⁻¹ M_X`.
Source: C8 `HigherDirectImage.constantPushforwardMap`; ported `TopCat.SheafCohomology.constantSheafIsoPullback_unit`,
`Stacks.Cohomology.BaseChange.abelianSheafBaseChange_hom_app_unit`; Mathlib `CategoryTheory.constantSheafAdj`. -/
theorem fibreBaseChange_constant (M : AddCommGrpCat.{0}) :
    (Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).map
        (HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap d.hom M) ≫
      (fibreBaseChange d hd y).app ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) =
    (TopCat.SheafCohomology.constantSheafIsoPullback
        (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).inv.app M ≫
      HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap
        (ProperBaseChangeDeck.fibreSelfMap d.hom hd y) M ≫
      (Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).map
        ((TopCat.SheafCohomology.constantSheafIsoPullback
          (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).hom.app M) := by
  refine (cancel_epi ((TopCat.SheafCohomology.constantSheafIsoPullback
    (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).hom.app M)).1 ?_
  rw [Iso.hom_inv_id_app_assoc]
  apply ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of (ProperBaseChange.fiber f y))).homEquiv M
    _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp only [Functor.map_comp]
  have L3 := congrArg ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤)).map
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
      (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).unit.naturality
        (HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap d.hom M))
  rw [Functor.map_comp, Functor.map_comp] at L3
  have L3' : ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤)).map
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
          (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).unit.app
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) ≫
        ((sheafSections (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y)))
          AddCommGrpCat.{0}).obj (op ⊤)).map
          ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).map
            (HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap d.hom M)) =
      ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤)).map
          (HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap d.hom M) ≫
        ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤)).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
            (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).unit.app
              ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj
                ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))) :=
    L3.symm
  have L5 := Stacks.Cohomology.BaseChange.abelianSheafBaseChange_hom_app_unit d.hom
    (ProperBaseChangeDeck.fibreSelfMap d.hom hd y) (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))
    (Stacks.subsetInclusion X (ProperBaseChange.fiber f y)) (fibreInclusion_comm d hd y)
    ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) ⊤
  rw [pushforward_eqToIso_hom_app_hom_app (fibreInclusion_comm d hd y)] at L5
  have L5' : ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤)).map
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
          (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).unit.app
            ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj
              ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))) ≫
        ((sheafSections (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y)))
          AddCommGrpCat.{0}).obj (op ⊤)).map
          ((fibreBaseChange d hd y).app ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
          (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).unit.app
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)).hom.app
          (op ((Opens.map d.hom).obj ⊤)) ≫
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)).obj.map
          (eqToHom (by rw [fibreInclusion_comm d hd y]) :
            (Opens.map (ProperBaseChangeDeck.fibreSelfMap d.hom hd y ≫
              Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).obj ⊤ ⟶
            (Opens.map (Stacks.subsetInclusion X (ProperBaseChange.fiber f y) ≫ d.hom)).obj ⊤).op :=
    L5
  have L6' : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M).obj.map
        (homOfLE (le_top : (Opens.map d.hom).obj ⊤ ≤ ⊤)).op ≫
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
          (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).unit.app
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)).hom.app
          (op ((Opens.map d.hom).obj ⊤)) =
      ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤)).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
            (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).unit.app
              ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).obj
          ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))).obj.map
          (homOfLE (le_top : (Opens.map d.hom).obj ⊤ ≤ ⊤)).op :=
    (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
      (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).unit.app
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)).hom.naturality
          (homOfLE (le_top : (Opens.map d.hom).obj ⊤ ≤ ⊤)).op)
  have Lfin : ((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).obj
          ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))).obj.map
          (homOfLE (le_top : (Opens.map d.hom).obj ⊤ ≤ ⊤)).op ≫
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)).obj.map
          (eqToHom (by rw [fibreInclusion_comm d hd y]) :
            (Opens.map (ProperBaseChangeDeck.fibreSelfMap d.hom hd y ≫
              Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).obj ⊤ ⟶
            (Opens.map (Stacks.subsetInclusion X (ProperBaseChange.fiber f y) ≫ d.hom)).obj ⊤).op =
      ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)).obj.map
          (homOfLE (le_top : (Opens.map (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).obj ⊤ ≤ ⊤)).op :=
    ((((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)).obj.map_comp _ _).symm).trans
        (congrArg _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (constantSheafIsoPullback_unit_fibre (f := f) y M)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (fun x ↦ _ ≫ x ≫ _) L3').trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg₂ (· ≫ ·) (constantPushforwardMap_unit d.hom M) L5').trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (fun x ↦ _ ≫ x ≫ _) L6').trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun x ↦ _ ≫ _ ≫ x) Lfin).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (constantSheafIsoPullback_unit_fibre (f := f) y M).symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (((TopCat.SheafCohomology.constantSheafIsoPullback
    (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).hom.app M).hom.naturality
      (homOfLE (le_top : (Opens.map (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).obj ⊤ ≤ ⊤)).op).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _)
    (constantPushforwardMap_unit (ProperBaseChangeDeck.fibreSelfMap d.hom hd y) M).symm).trans ?_
  exact Category.assoc _ _ _

end BaseChange

end HodgeLean.Foundations.Library.SheafLocalSystem.FibreDeckBaseChange
