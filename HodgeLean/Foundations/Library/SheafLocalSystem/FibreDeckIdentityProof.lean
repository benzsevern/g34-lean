module

public import HodgeLean.Foundations.Library.SheafLocalSystem.FibreDeckBaseChange
public import HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedCompObjIsoPostcomposeEdge
public import HodgeLean.Foundations.Library.SheafLocalSystem.TubeFibreClasses
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Functors.Pushforward.Injective

@[expose] public section

/-!
# The fibre deck identity

Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` and its proof, l.466–473
(checked against source, for the deck action motivating the derived comparison).

Let `f : X ⟶ Y` be a proper separated map, `d : X ≅ X` a homeomorphism over `Y`, `y : Y` and `d_y` the restriction of
`d` to the fibre `f⁻¹(y)`. This file gives `ProperBaseChangeDeck.FibreDeckIdentity` for every such datum
(`fibreDeckIdentity`):

* `stalkToFiberSections_deck_natTrans`: an equality of natural transformations
  `(d_* ⋙ f_*) ⋙ (-)_y ⟶ i⁻¹ ⋙ Γ(f⁻¹(y), -)`;
* `fibreDeck_core`: for every abelian sheaf `F` on `X` that is acyclic for `d_*`, the stalk at `y` of `R^q` of
  `d_* ⋙ f_* = f_*`, read through F1's stalk isomorphism and F1's degenerate Leray isomorphism along `d_y`, is the
  degreewise comparison `R^q(f ∘ d)_* F ≅ R^q f_*(d_* F)` followed by F1's stalk isomorphism at `d_* F` and `R^qΓ` of the
  base change map. Its proof chains the postcompose coherence (`RightDerivedCompObjIsoPostcomposeEdge`), the
  naturality of the comparison in the outer functor (`TubeFibreClasses`), its associativity, its inner naturality and
  step (5b);
* `deckComparison_eq`: C6's comparison is the inverse degreewise comparison followed by `R^q` of `d_* ⋙ f_* = f_*`;
* `fibreDeckIdentity`: the identity, from the three above, the naturality of the degenerate Leray isomorphism and
  step (5c) (`FibreDeckBaseChange.fibreBaseChange_constant`).

Scope: general sheaf theory on topological spaces, abelian-group coefficients; no G34 term.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.FibreDeckIdentityProof

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X Y : TopCat.{0}} {f : X ⟶ Y} (d : X ≅ X) (hd : d.hom ≫ f = f) (y : Y)

/-- **Step (5b) as natural transformations.** `eqToHom` of `d_* ⋙ f_* = f_*` on stalks at `y`, followed by F1's
degree-zero comparison, is F1's comparison after `d_*`, followed by the base change map on global sections of the
fibre and the identification `(d_y)_* ⋙ Γ = Γ`.
Source: `FibreDeckBaseChange.stalkToFiberSections_deck`; F1 `ProperBaseChange.stalkIsoFiberSections`,
`ProperBaseChange.pushforwardCompSectionsIso`. -/
theorem stalkToFiberSections_deck_natTrans (hclosed : IsClosedMap (f.hom : X → Y))
    (hcompact : IsCompact (ProperBaseChange.fiber f y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (hfun : Stacks.Topology.pushforwardSheafFunctor d.hom ⋙ Stacks.Topology.pushforwardSheafFunctor f =
      Stacks.Topology.pushforwardSheafFunctor f) :
    Functor.whiskerRight (eqToHom hfun) (Stacks.Topology.sheafStalkFunctor y) ≫
        (ProperBaseChange.stalkIsoFiberSections y hclosed hcompact hsep).hom =
      Functor.whiskerLeft (Stacks.Topology.pushforwardSheafFunctor d.hom)
          (ProperBaseChange.stalkIsoFiberSections y hclosed hcompact hsep).hom ≫
        Functor.whiskerRight (FibreDeckBaseChange.fibreBaseChange d hd y)
          (Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))) ≫
        Functor.whiskerLeft (Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y))
          (ProperBaseChange.pushforwardCompSectionsIso (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).hom := by
  refine NatTrans.ext (funext fun G ↦ ?_)
  refine (NatTrans.comp_app _ _ G).trans ?_
  refine Eq.trans ?_ (NatTrans.comp_app _ _ G).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (NatTrans.comp_app _ _ G)).symm
  refine (congrArg (fun x ↦ (Stacks.Topology.sheafStalkFunctor y).map x ≫ _) (eqToHom_app hfun G)).trans ?_
  exact (FibreDeckBaseChange.stalkToFiberSections_deck d hd y G _).trans
    (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- **The core of the fibre deck identity.** For an abelian sheaf `F` on `X` that is acyclic for `d_*`, the stalk at `y`
of `R^q` of `d_* ⋙ f_* = f_*`, followed by F1's stalk isomorphism and F1's degenerate Leray isomorphism along `d_y`, is
the degreewise comparison `R^q(f ∘ d)_* F ≅ R^q f_*(d_* F)` on stalks, followed by F1's stalk isomorphism at `d_* F` and
`R^qΓ` of the base change map `i⁻¹(d_* F) ⟶ (d_y)_* i⁻¹ F`. Source: The Stacks Project (2026 online edition), Tag 015M
(the comparison of a composite of derived functors; citation not checked against the text) and Tag 09V5 (checked against
source in F1's port);
`RightDerivedCompObjIsoPostcomposeEdge.rightDerivedCompObjIsoPostcompose_of_preservesInjectiveObjects`,
`RightDerivedCompObjIsoPostcomposeEdge.rightDerivedCompObjIso_hom_innerNaturality`,
`TubeFibreClasses.rightDerivedCompObjIsoHomNaturality`, `TubeFibreClasses.rightDerivedCompObjIso_hom_assoc`,
`stalkToFiberSections_deck_natTrans`. -/
theorem fibreDeck_core (hclosed : IsClosedMap (f.hom : X → Y))
    (hcompact : IsCompact (ProperBaseChange.fiber f y)) (hsep : IsSeparatedMap (f.hom : X → Y)) (q : ℕ)
    (hfun : Stacks.Topology.pushforwardSheafFunctor d.hom ⋙ Stacks.Topology.pushforwardSheafFunctor f =
      Stacks.Topology.pushforwardSheafFunctor f)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (hF : (Stacks.Topology.pushforwardSheafFunctor d.hom).rightAcyclic F) :
    (Stacks.Topology.sheafStalkFunctor y).map ((NatTrans.rightDerived (eqToHom hfun) q).app F) ≫
        (ProperBaseChange.higherDirectImageStalkIso y hclosed hcompact hsep q F).hom ≫
        (ProperBaseChange.rightDerivedSectionsIsoOfIsZero (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)
          ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj F)
          (FibreDeckBaseChange.isZero_rightDerived_fibreSelfMap d hd y _) q).hom =
      (Stacks.Topology.sheafStalkFunctor y).map
          (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (Stacks.Topology.pushforwardSheafFunctor d.hom)
            (Stacks.Topology.pushforwardSheafFunctor f)
            (fun I hI ↦ HodgeLean.Foundations.Library.HigherDirectImage.rightAcyclic_pushforward_of_injective d.hom f
              I hI) F hF q).hom ≫
        (ProperBaseChange.higherDirectImageStalkIso y hclosed hcompact hsep q
          ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj F)).hom ≫
        ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map
          ((FibreDeckBaseChange.fibreBaseChange d hd y).app F) := by
  -- acyclicity side conditions
  have hinj : ∀ I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}, Injective I →
      Injective ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj I) := fun I hI ↦
    Adjunction.map_injective (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} d.hom) I hI
  have hfS : ∀ I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}, Injective I →
      (Stacks.Topology.pushforwardSheafFunctor f).rightAcyclic
        ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj I) := fun I hI ↦
    HodgeLean.Foundations.Library.HigherDirectImage.rightAcyclic_pushforward_of_injective d.hom f I hI
  have hfSst : ∀ I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}, Injective I →
      (Stacks.Topology.pushforwardSheafFunctor f ⋙ Stacks.Topology.sheafStalkFunctor y).rightAcyclic
        ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj I) := fun I hI ↦
    have := hinj I hI
    Functor.rightAcyclic_of_injective _ _
  have hresΓd : ∀ I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}, Injective I →
      (Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y) ⋙
        Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightAcyclic
          ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj I) := fun I hI ↦
    have := hinj I hI
    Functor.rightAcyclic_of_injective _ _
  have hΓres : ∀ I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}, Injective I →
      (Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightAcyclic
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj I) := fun I _ ↦
    ProperBaseChange.rightAcyclic_sections_restriction_of_injective y hcompact hsep I
  have hΓresd : ∀ I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}, Injective I →
      (Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightAcyclic
        ((Stacks.Topology.pushforwardSheafFunctor d.hom ⋙
          Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj I) := fun I hI ↦
    have := hinj I hI
    ProperBaseChange.rightAcyclic_sections_restriction_of_injective y hcompact hsep _
  have hres : ∀ G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0},
      (Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).rightAcyclic G := fun G ↦
    Functor.rightAcyclic_of_exact _ G
  have := ProperBaseChange.preservesFiniteLimits_pushforwardSheafFunctor
    (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)
  have hdy : ∀ G : Sheaf (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) AddCommGrpCat.{0},
      (Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).rightAcyclic G :=
    fun G ↦ (Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ G).2
      (FibreDeckBaseChange.isZero_rightDerived_fibreSelfMap d hd y G)
  have hdres : (Stacks.Topology.pushforwardSheafFunctor d.hom ⋙
      Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).rightAcyclic F :=
    FibreDeckBaseChange.rightAcyclic_comp_of_rightAcyclic _ _ (fun I _ ↦ hres _) F hF (hres _)
  have hresdy : (Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y) ⋙
      Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).rightAcyclic F :=
    FibreDeckBaseChange.rightAcyclic_comp_of_rightAcyclic _ _ (fun I _ ↦ hdy _) F (hres F) (hdy _)
  have hΓresdy : ∀ I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}, Injective I →
      (Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightAcyclic
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y) ⋙
          Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).obj I) :=
    fun I hI ↦ FibreDeckBaseChange.rightAcyclic_sections_pushforward_of_isZero _ _
      (FibreDeckBaseChange.isZero_rightDerived_fibreSelfMap d hd y _) (hΓres I hI)
  have hdyΓres : ∀ I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}, Injective I →
      (Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y) ⋙
        Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightAcyclic
          ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj I) :=
    fun I hI ↦ FibreDeckBaseChange.rightAcyclic_pushforward_comp_sections _ _ (hΓres I hI)
  have hΓdy : ∀ I : Sheaf (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) AddCommGrpCat.{0},
      Injective I → (Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightAcyclic
        ((Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).obj I) :=
    fun I _ ↦ ProperBaseChange.rightAcyclic_sections_pushforward_of_injective _ I
  -- the six coherences
  have hA := RightDerivedCompObjIsoPostcomposeEdge.rightDerivedCompObjIsoPostcompose_of_preservesInjectiveObjects
    (Stacks.Topology.pushforwardSheafFunctor d.hom) (Stacks.Topology.pushforwardSheafFunctor f)
    (Stacks.Topology.sheafStalkFunctor y) hfS hfSst F hF q
  unfold RightDerivedCompObjIsoCoherence.RightDerivedCompObjIsoPostcompose at hA
  have hB := TubeFibreClasses.rightDerivedCompObjIsoHomNaturality (E := AddCommGrpCat.{0})
    (Stacks.Topology.pushforwardSheafFunctor d.hom)
    (Stacks.Topology.pushforwardSheafFunctor f ⋙ Stacks.Topology.sheafStalkFunctor y)
    (Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y) ⋙
      Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y)))
    (ProperBaseChange.stalkIsoFiberSections y hclosed hcompact hsep).hom hfSst hresΓd F hF q
  unfold ParabolicFibreDerived.CompObjIsoHomSquare at hB
  have hC := TubeFibreClasses.rightDerivedCompObjIso_hom_assoc (Stacks.Topology.pushforwardSheafFunctor d.hom)
    (Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y))
    (Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))) hresΓd hΓres hΓresd F hF (hres _)
    hdres q
  have hD := RightDerivedCompObjIsoPostcomposeEdge.rightDerivedCompObjIso_hom_innerNaturality
    (Stacks.Topology.pushforwardSheafFunctor d.hom ⋙
      Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y))
    (Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y) ⋙
      Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y))
    (Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y)))
    (FibreDeckBaseChange.fibreBaseChange d hd y) hΓresd hΓresdy F hdres hresdy q
  have hE := TubeFibreClasses.rightDerivedCompObjIso_hom_assoc
    (Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y))
    (Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y))
    (Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))) hdyΓres hΓdy hΓresdy F (hres F)
    (hdy _) hresdy q
  have hF6 := TubeFibreClasses.rightDerivedCompObjIsoHomNaturality (E := AddCommGrpCat.{0})
    (Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y))
    (Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y) ⋙
      Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y)))
    (Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y)))
    (ProperBaseChange.pushforwardCompSectionsIso (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).hom hdyΓres hΓres F
    (hres F) q
  unfold ParabolicFibreDerived.CompObjIsoHomSquare at hF6
  have hπ := (Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso
    (ProperBaseChange.pushforwardCompSectionsIso (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)) q).hom_inv_id_app
      ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj F)
  have hF' := (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hπ.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hF6.symm)))
  -- degree zero
  have h0 := congrArg (fun τ ↦ (NatTrans.rightDerived τ q).app F)
    (stalkToFiberSections_deck_natTrans d hd y hclosed hcompact hsep hfun)
  simp only [NatTrans.rightDerived_comp, NatTrans.comp_app] at h0
  have hobj : ((Stacks.Topology.pushforwardSheafFunctor d.hom ⋙
      Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj F =
      ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj F := by
    show ((Stacks.Topology.pushforwardSheafFunctor (d.hom ≫ f)).rightDerived q).obj F = _
    rw [hd]
  have hP := FibreDeckBaseChange.rightDerivedPostcomposeIso_hom_app_eqToHom hfun
    (Stacks.Topology.sheafStalkFunctor y) q F hobj
  unfold ProperBaseChange.higherDirectImageStalkIso ProperBaseChange.rightDerivedSectionsIsoOfIsZero
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  -- the left side
  refine (congrArg (fun x ↦ (Stacks.Topology.sheafStalkFunctor y).map x ≫ _)
    (FibreDeckBaseChange.rightDerived_eqToHom_app hfun q F hobj)).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun x ↦ _ ≫ _ ≫ x) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) hP).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (fun x ↦ _ ≫ x ≫ _) h0).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans ?_
  -- the right side
  refine Eq.symm ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun x ↦ _ ≫ _ ≫ x) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) hA).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (fun x ↦ _ ≫ x ≫ _) hB.symm).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun x ↦ _ ≫ _ ≫ x) (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (fun x ↦ _ ≫ _ ≫ x ≫ _) hC.symm).trans ?_
  refine (congrArg (fun x ↦ _ ≫ _ ≫ x) hD.symm).trans ?_
  refine (congrArg (fun x ↦ _ ≫ _ ≫ _ ≫ x) hE).trans ?_
  refine (congrArg (fun x ↦ _ ≫ _ ≫ _ ≫ x ≫ _) hF').trans ?_
  exact congrArg (fun x ↦ _ ≫ _ ≫ _ ≫ x) ((Category.assoc _ _ _).trans (Category.assoc _ _ _))

/-- **C6's comparison along `d`** is the inverse of the degreewise comparison `R^q(f ∘ d)_* M_X ≅ R^q f_*(d_* M_X)`
followed by `R^q` of `d_* ⋙ f_* = f_*`.
Source: C6 `HigherDirectImage.higherDirectImage_comp_iso_of_acyclic` (its first factor is `R^q` of
`pushforwardSheafFunctorCompIso = Iso.refl`); `FibreDeckBaseChange.rightDerived_eqToHom_app`; Mathlib
`NatTrans.rightDerived_id`. -/
theorem deckComparison_eq (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))) (q : ℕ)
    (hfun : Stacks.Topology.pushforwardSheafFunctor d.hom ⋙ Stacks.Topology.pushforwardSheafFunctor f =
      Stacks.Topology.pushforwardSheafFunctor f) :
    ProperBaseChangeDeck.deckComparison f d hd M hacyc q =
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (Stacks.Topology.pushforwardSheafFunctor d.hom)
          (Stacks.Topology.pushforwardSheafFunctor f)
          (fun I hI ↦ HodgeLean.Foundations.Library.HigherDirectImage.rightAcyclic_pushforward_of_injective d.hom f
            I hI) ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)
          ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ _).2 hacyc) q).inv ≫
        (NatTrans.rightDerived (eqToHom hfun) q).app
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) := by
  have hobj : ((Stacks.Topology.pushforwardSheafFunctor d.hom ⋙
      Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) =
      ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) := by
    show ((Stacks.Topology.pushforwardSheafFunctor (d.hom ≫ f)).rightDerived q).obj _ = _
    rw [hd]
  have hπc : (NatTrans.rightDerived
      (HodgeLean.Foundations.Library.HigherDirectImage.pushforwardSheafFunctorCompIso d.hom f).inv q).app
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) = 𝟙 _ := by
    show (NatTrans.rightDerived (𝟙 (Stacks.Topology.pushforwardSheafFunctor (d.hom ≫ f))) q).app _ = 𝟙 _
    exact congrArg (fun τ ↦ NatTrans.app τ ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))
      (NatTrans.rightDerived_id _ q)
  unfold ProperBaseChangeDeck.deckComparison
    HodgeLean.Foundations.Library.HigherDirectImage.higherDirectImage_comp_iso_of_acyclic
  rw [Iso.trans_inv, Iso.app_inv]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (((congrArg (fun x ↦ x ≫ eqToHom _) hπc).trans
    (Category.id_comp _)).trans (FibreDeckBaseChange.rightDerived_eqToHom_app hfun q _ hobj).symm))

/-- **The fibre deck identity (G3b-1b, derived form)**, for every proper separated map `f : X ⟶ Y`, homeomorphism
`d` of `X` over `Y`, coefficient group `M`, point `y : Y` and degree `q`. Source: The Stacks Project (2026 online
edition), Tag 015M (the comparison of a composite of derived functors; citation not checked against the text) and
Tag 09V5 (checked against source in F1's port); `fibreDeck_core`, `deckComparison_eq`,
`FibreDeckBaseChange.fibreBaseChange_constant`,
`FibreDeckBaseChange.rightDerivedSectionsIsoOfIsZero_hom_naturality`. -/
theorem fibreDeckIdentity (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)))
    (hacycy : ∀ p : ℕ, 0 < p → IsZero
      (((Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).rightDerived p).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) AddCommGrpCat.{0}).obj
          M)))
    (q : ℕ) :
    ProperBaseChangeDeck.FibreDeckIdentity hf hsep d hd M hacyc y hacycy q := by
  have hfun : Stacks.Topology.pushforwardSheafFunctor d.hom ⋙ Stacks.Topology.pushforwardSheafFunctor f =
      Stacks.Topology.pushforwardSheafFunctor f :=
    congrArg Stacks.Topology.pushforwardSheafFunctor hd
  have hF : (Stacks.Topology.pushforwardSheafFunctor d.hom).rightAcyclic
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) :=
    (Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ _).2 hacyc
  have hcore := fibreDeck_core d hd y hf.isClosedMap (hf.isCompact_preimage isCompact_singleton) hsep q hfun
    ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) hF
  have hstar : (Stacks.Topology.sheafStalkFunctor y).map (ProperBaseChangeDeck.deckComparison f d hd M hacyc q) ≫
      (ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap (hf.isCompact_preimage isCompact_singleton) hsep q
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)).hom ≫
      (ProperBaseChange.rightDerivedSectionsIsoOfIsZero (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))
        (FibreDeckBaseChange.isZero_rightDerived_fibreSelfMap d hd y _) q).hom =
      (ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap (hf.isCompact_preimage isCompact_singleton) hsep q
        ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))).hom ≫
      ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map
        ((FibreDeckBaseChange.fibreBaseChange d hd y).app
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) := by
    rw [deckComparison_eq d hd M hacyc q hfun, Functor.map_comp]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) hcore).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (((Stacks.Topology.sheafStalkFunctor y).map_comp _ _).symm.trans
        ((congrArg (Stacks.Topology.sheafStalkFunctor y).map (Iso.inv_hom_id _)).trans
          ((Stacks.Topology.sheafStalkFunctor y).map_id _)))).trans (Category.id_comp _))
  have hstar' := (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans hstar)).trans
    (Category.assoc _ _ _))
  have hnat := FibreDeckBaseChange.rightDerivedSectionsIsoOfIsZero_hom_naturality
    (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)
    ((TopCat.SheafCohomology.constantSheafIsoPullback
      (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).hom.app M) hacycy
    (FibreDeckBaseChange.isZero_rightDerived_fibreSelfMap d hd y _) q
  have hnat' := (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 hnat.symm).trans (Category.assoc _ _ _))
  have h5c := FibreDeckBaseChange.fibreBaseChange_constant d hd y M
  unfold ProperBaseChangeDeck.FibreDeckIdentity ProperBaseChangeDeck.fibreDerivedPullback
    ProperBaseChangeDeck.derivedConstantPullback
  refine (congrArg (_ ≫ ·) hstar').trans ?_
  refine Eq.symm ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun x ↦ _ ≫ _ ≫ x) hnat').trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (fun x ↦ _ ≫ x ≫ _)
    (((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map_comp _
      _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _)
    (((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map_comp _
      _).symm).trans ?_
  refine (congrArg (fun x ↦
    ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map x ≫ _)
      h5c.symm).trans ?_
  refine (congrArg (· ≫ _)
    (((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map_comp _
      _)).trans ?_
  exact Category.assoc _ _ _

end HodgeLean.Foundations.Library.SheafLocalSystem.FibreDeckIdentityProof
