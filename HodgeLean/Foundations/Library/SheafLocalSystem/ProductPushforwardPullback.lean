module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ProductHigherDirectImage
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Functors.Pullback.UnitOnSections

@[expose] public section

/-!
# Degree-zero proper base change for a product with a compact Hausdorff space (chain C input (d1))

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.473, citing DW1 arXiv:math/0310139v2 §2.1 (local triviality of the
configuration; the parabolic cohomology of the trivial family over a chart is the constant sheaf on the cohomology
of the model fibre). Iversen, *Cohomology of Sheaves*, Universitext (1986), §VII.1 (proper base change in degree
zero for the projection `V × Z → V`, `Z` compact Hausdorff; citation not checked against the text); Godement,
*Topologie algébrique et théorie des faisceaux* (1958), II.4.11 (sections over a compact fibre; citation not
checked against the text).

For spaces `V`, `Z` with `Z` compact Hausdorff, `prV : V × Z → V`, `prZ : V × Z → Z` the projections, `c(V)` the
constant sheaf functor on `V` and `Γ(Z)` global sections on `Z`:

* `isIso_pullbackAdjunction_unit_app_of_iso`: the unit `G ⟶ e_* e⁻¹ G` of the inverse image along a homeomorphism
  `e` is an isomorphism (element-free, from F1's `pullbackCompIso_unit` and `pullbackIdIso_unit`);
* `pullbackSectionsNat`: the pullback map `Γ(Z, G) → Γ(V × Z, prZ⁻¹ G) = Γ(V, prV_* prZ⁻¹ G)`, natural in `G`;
* `comparison : Γ(Z) ⋙ c(V) ⟶ prZ⁻¹ ⋙ prV_*`, its adjoint under `c(V) ⊣ Γ(V)`;
* `stalk_comparison_bijective`: at `v : V` the stalk map of `comparison` is bijective. Read through the constant
  section `Γ(Z, G) ≅ c(V)(Γ(Z, G))_v` and F1's degree-zero proper base change
  `(prV_* F)_v ≅ Γ(prV⁻¹(v), F|)`, it is the pullback of sections along the homeomorphism `prV⁻¹(v) ≅ Z`;
* `productPushforwardPullbackIso_nonempty` (an input of `ProductHigherDirectImage`):
  `prZ⁻¹ ⋙ prV_* ≅ Γ(Z) ⋙ c(V)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology Stacks.Topology
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open HodgeLean.Foundations.Library.SheafLocalSystem.ProductHigherDirectImage

namespace HodgeLean.Foundations.Library.SheafLocalSystem.ProductPushforwardPullback

section Homeomorph

/-- The unit of the inverse image along a map equal to the identity is an isomorphism.
Source: F1 `TopCat.SheafCohomology.pullbackIdIso_unit` (The Stacks Project, Tag 01FF). -/
theorem isIso_pullbackAdjunction_unit_app_of_eq_id {Y : TopCat.{0}} (k : Y ⟶ Y) (hk : k = 𝟙 Y)
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) :
    IsIso ((TopCat.SheafCohomology.pullbackAdjunction k).unit.app F) := by
  subst hk
  haveI : IsIso ((TopCat.SheafCohomology.pullbackAdjunction (𝟙 Y)).unit.app F ≫
      (TopCat.SheafCohomology.sheafPushforward (𝟙 Y)).map
        ((TopCat.SheafCohomology.pullbackIdIso Y).hom.app F)) := by
    rw [TopCat.SheafCohomology.pullbackIdIso_unit]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_right _
    ((TopCat.SheafCohomology.sheafPushforward (𝟙 Y)).map ((TopCat.SheafCohomology.pullbackIdIso Y).hom.app F))

/-- If `g ≫ f = 𝟙`, the composite of the unit along `f` and the pushforward of the unit along `g` is an isomorphism.
Source: F1 `TopCat.SheafCohomology.pullbackCompIso_unit`; `isIso_pullbackAdjunction_unit_app_of_eq_id`. -/
theorem isIso_unit_comp_unit_of_comp_eq_id {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X) (hgf : g ≫ f = 𝟙 Y)
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) :
    IsIso ((TopCat.SheafCohomology.pullbackAdjunction f).unit.app F ≫
      (TopCat.SheafCohomology.sheafPushforward f).map
        ((TopCat.SheafCohomology.pullbackAdjunction g).unit.app ((sheafPullback f).obj F))) := by
  rw [← TopCat.SheafCohomology.pullbackCompIso_unit f g F]
  exact IsIso.comp_isIso' (isIso_pullbackAdjunction_unit_app_of_eq_id (g ≫ f) hgf F)
    ((TopCat.SheafCohomology.sheafPushforward (g ≫ f)).mapIso
      ((TopCat.SheafCohomology.pullbackCompIso f g).app F)).isIso_hom

/-- **The unit `G ⟶ e_* e⁻¹ G` of the inverse image along a homeomorphism is an isomorphism.** The unit along `e.hom`
is a split monomorphism and the pushforward of the unit along `e.inv` is both split mono and epi.
Source: `isIso_unit_comp_unit_of_comp_eq_id`; Mathlib `CategoryTheory.isIso_of_epi_of_isSplitMono`. -/
theorem isIso_pullbackAdjunction_unit_app_of_iso {X Y : TopCat.{0}} (m : X ⟶ Y) (e : X ≅ Y) (hm : m = e.hom)
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) :
    IsIso ((TopCat.SheafCohomology.pullbackAdjunction m).unit.app F) := by
  subst hm
  let u := (TopCat.SheafCohomology.pullbackAdjunction e.inv).unit.app ((sheafPullback e.hom).obj F)
  let w := (TopCat.SheafCohomology.sheafPushforward e.inv).map
    ((TopCat.SheafCohomology.pullbackAdjunction e.hom).unit.app ((sheafPullback e.inv).obj
      ((sheafPullback e.hom).obj F)))
  haveI h1 := isIso_unit_comp_unit_of_comp_eq_id e.hom e.inv e.inv_hom_id F
  haveI h2 : IsIso (u ≫ w) := isIso_unit_comp_unit_of_comp_eq_id e.inv e.hom e.hom_inv_id _
  haveI : IsSplitMono u := IsSplitMono.mk' ⟨w ≫ inv (u ≫ w), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  haveI : IsSplitMono ((TopCat.SheafCohomology.sheafPushforward e.hom).map u) := inferInstance
  haveI : Epi ((TopCat.SheafCohomology.sheafPushforward e.hom).map u) :=
    epi_of_epi ((TopCat.SheafCohomology.pullbackAdjunction e.hom).unit.app F) _
  haveI : IsIso ((TopCat.SheafCohomology.sheafPushforward e.hom).map u) := isIso_of_epi_of_isSplitMono _
  exact IsIso.of_isIso_comp_right _ ((TopCat.SheafCohomology.sheafPushforward e.hom).map u)

end Homeomorph

section Product

variable (V Z : Type) [TopologicalSpace V] [TopologicalSpace Z]

/-- The pullback map on global sections `Γ(Z, G) → Γ(V × Z, prZ⁻¹ G) = Γ(V, prV_* prZ⁻¹ G)`, natural in `G`.
Source: F1 `TopCat.SheafCohomology.pullbackAdjunction` (global sections of its unit). -/
def pullbackSectionsNat :
    Stacks.Topology.sectionsFunctor (TopCat.of Z) ⟶
      (sheafPullback (prZ V Z) ⋙ pushforwardSheafFunctor (prV V Z)) ⋙
        (sheafSections (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0}).obj (op ⊤) where
  app G := (Stacks.Topology.sectionsFunctor (TopCat.of Z)).map
    ((TopCat.SheafCohomology.pullbackAdjunction (prZ V Z)).unit.app G)
  naturality G G' β := by
    have h := congrArg (Stacks.Topology.sectionsFunctor (TopCat.of Z)).map
      ((TopCat.SheafCohomology.pullbackAdjunction (prZ V Z)).unit.naturality β)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h

/-- **The comparison `Γ(Z) ⋙ c(V) ⟶ prZ⁻¹ ⋙ prV_*`**, adjoint under `c(V) ⊣ Γ(V)` to the pullback map on global
sections.
Source: Mathlib `CategoryTheory.constantSheafAdj`, `CategoryTheory.Adjunction.homEquiv_naturality_left_symm`,
`CategoryTheory.Adjunction.homEquiv_naturality_right_symm`. -/
def comparison :
    Stacks.Topology.sectionsFunctor (TopCat.of Z) ⋙
        constantSheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0} ⟶
      sheafPullback (prZ V Z) ⋙ pushforwardSheafFunctor (prV V Z) where
  app G := ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of V)).homEquiv _ _).symm
    ((pullbackSectionsNat V Z).app G)
  naturality G G' β := by
    refine ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of V)).homEquiv_naturality_left_symm
      _ _).symm.trans ?_
    refine Eq.trans ?_ ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of V)).homEquiv_naturality_right_symm
      _ _)
    exact congrArg _ ((pullbackSectionsNat V Z).naturality β)

/-- The comparison after the unit of `c(V) ⊣ Γ(V)` is the pullback map on global sections.
Source: Mathlib `CategoryTheory.Adjunction.homEquiv_unit`. -/
theorem unit_comp_comparison (G : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0}) :
    (TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of V)).unit.app
        ((Stacks.Topology.sectionsFunctor (TopCat.of Z)).obj G) ≫
      ((sheafSections (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0}).obj (op ⊤)).map
        ((comparison V Z).app G) = (pullbackSectionsNat V Z).app G :=
  ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of V)).homEquiv_unit _ _ _).symm.trans
    (((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of V)).homEquiv _ _).apply_symm_apply _)

/-- The unit of `c(V) ⊣ Γ(V)` is the constant global section.
Source: Mathlib `CategoryTheory.constantSheafAdj` (definition), `CategoryTheory.Adjunction.comp_unit_app`. -/
theorem constantSheafAdjunction_unit_apply (A : AddCommGrpCat.{0}) (a : A) :
    (TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of V)).unit.app A a =
      Weil.ConstantSheafSections.constSection (X := TopCat.of V) A ⊤ a :=
  rfl

/-- `prV` is a proper map for a compact `Z`.
Source: Mathlib `isProperMap_fst_of_compactSpace`. -/
theorem isProperMap_prV [CompactSpace Z] : IsProperMap ((prV V Z).hom : V × Z → V) :=
  isProperMap_fst_of_compactSpace

/-- `prV` is a separated map for a Hausdorff `Z`.
Source: Mathlib `t2_separation`. -/
theorem isSeparatedMap_prV [T2Space Z] : IsSeparatedMap ((prV V Z).hom : V × Z → V) := by
  intro p₁ p₂ he hne
  have hz : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext he h)
  obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := t2_separation hz
  exact ⟨Prod.snd ⁻¹' A, Prod.snd ⁻¹' B, hA.preimage continuous_snd, hB.preimage continuous_snd, hpA, hpB,
    hAB.preimage _⟩

/-- On the fibre of `prV` over `v`, the composite of F1's degree-zero comparison, the germ at `v` and the pullback
map on global sections is global sections of the unit of the inverse image along the homeomorphism `fiberIso`,
followed by the identification `(i ≫ prZ)⁻¹ ≅ i⁻¹ prZ⁻¹` of the inclusion `i` of the fibre.
Source: ported Stacks `Stacks.Topology.fiberStalkSectionsMap_germ`, `Stacks.Topology.ambientSection_eq_unit`;
F1 `TopCat.SheafCohomology.pullbackCompIso_unit`. -/
theorem fiberStalkSectionsMap_germ_pullbackSections
    (G : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0}) (v : V)
    (a : (Stacks.Topology.sectionsFunctor (TopCat.of Z)).obj G) :
    fiberStalkSectionsMap (prV V Z) v ((sheafPullback (prZ V Z)).obj G)
        (TopCat.Presheaf.germ ((pushforwardSheafFunctor (prV V Z)).obj
          ((sheafPullback (prZ V Z)).obj G)).obj ⊤ v trivial ((pullbackSectionsNat V Z).app G a)) =
      (Stacks.Topology.sectionsFunctor (TopCat.of Z)).map
        ((TopCat.SheafCohomology.pullbackAdjunction
            (Stacks.subsetInclusion (TopCat.of (V × Z)) (ProperBaseChange.fiber (prV V Z) v) ≫ prZ V Z)).unit.app
              G ≫
          (TopCat.SheafCohomology.sheafPushforward
            (Stacks.subsetInclusion (TopCat.of (V × Z)) (ProperBaseChange.fiber (prV V Z) v) ≫ prZ V Z)).map
            ((TopCat.SheafCohomology.pullbackCompIso (prZ V Z)
              (Stacks.subsetInclusion (TopCat.of (V × Z)) (ProperBaseChange.fiber (prV V Z) v))).hom.app G)) a := by
  refine (Stacks.Topology.fiberStalkSectionsMap_germ (prV V Z) v ((sheafPullback (prZ V Z)).obj G) ⊤ trivial
    ((pullbackSectionsNat V Z).app G a)).trans ?_
  have h1 := Stacks.Topology.ambientSection_eq_unit
    (Stacks.subsetInclusion (TopCat.of (V × Z)) (ProperBaseChange.fiber (prV V Z) v))
    ((sheafPullback (prZ V Z)).obj G) ⊤
  have h2 := TopCat.SheafCohomology.pullbackCompIso_unit (prZ V Z)
    (Stacks.subsetInclusion (TopCat.of (V × Z)) (ProperBaseChange.fiber (prV V Z) v)) G
  refine (ConcreteCategory.congr_hom h1 ((pullbackSectionsNat V Z).app G a)).trans ?_
  refine Eq.trans ?_
    (ConcreteCategory.congr_hom (congrArg (Stacks.Topology.sectionsFunctor (TopCat.of Z)).map h2) a).symm
  rfl

/-- **The stalk maps of `comparison` are bijective** for a compact Hausdorff `Z`.
Source: `fiberStalkSectionsMap_germ_pullbackSections`, `isIso_pullbackAdjunction_unit_app_of_iso`, `fiberIso_hom`;
ported Stacks `Stacks.Topology.isIso_fiberStalkSectionsMap` (The Stacks Project, Tag 09V3) and
`Weil.ConstantSheafSections.germ_constSection_top_bijective` (Tag 01EW). -/
theorem stalk_comparison_bijective [CompactSpace Z] [T2Space Z]
    (G : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0}) (v : V) :
    Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} v).map ((comparison V Z).app G).hom) := by
  set A := (Stacks.Topology.sectionsFunctor (TopCat.of Z)).obj G
  have hs := Weil.ConstantSheafSections.germ_constSection_top_bijective (X := TopCat.of V) A v
  haveI : IsIso (fiberStalkSectionsMap (prV V Z) v ((sheafPullback (prZ V Z)).obj G)) :=
    isIso_fiberStalkSectionsMap (prV V Z) v (isProperMap_prV V Z).isClosedMap
      ((isProperMap_prV V Z).isCompact_preimage isCompact_singleton) (isSeparatedMap_prV V Z) _
  have hT := ConcreteCategory.bijective_of_isIso
    (fiberStalkSectionsMap (prV V Z) v ((sheafPullback (prZ V Z)).obj G))
  let i := Stacks.subsetInclusion (TopCat.of (V × Z)) (ProperBaseChange.fiber (prV V Z) v)
  haveI : IsIso ((TopCat.SheafCohomology.pullbackAdjunction (i ≫ prZ V Z)).unit.app G) :=
    isIso_pullbackAdjunction_unit_app_of_iso (i ≫ prZ V Z) (fiberIso V Z v) (fiberIso_hom V Z v).symm G
  have hκ := ConcreteCategory.bijective_of_isIso ((Stacks.Topology.sectionsFunctor (TopCat.of Z)).map
    ((TopCat.SheafCohomology.pullbackAdjunction (i ≫ prZ V Z)).unit.app G ≫
      (TopCat.SheafCohomology.sheafPushforward (i ≫ prZ V Z)).map
        ((TopCat.SheafCohomology.pullbackCompIso (prZ V Z) i).hom.app G)))
  have hpt : ∀ a : A, fiberStalkSectionsMap (prV V Z) v ((sheafPullback (prZ V Z)).obj G)
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} v).map ((comparison V Z).app G).hom
        (TopCat.Presheaf.germ
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0}).obj A).obj ⊤ v
            (Opens.mem_top v) (Weil.ConstantSheafSections.constSection (X := TopCat.of V) A ⊤ a))) =
      (Stacks.Topology.sectionsFunctor (TopCat.of Z)).map
        ((TopCat.SheafCohomology.pullbackAdjunction (i ≫ prZ V Z)).unit.app G ≫
          (TopCat.SheafCohomology.sheafPushforward (i ≫ prZ V Z)).map
            ((TopCat.SheafCohomology.pullbackCompIso (prZ V Z) i).hom.app G)) a := by
    intro a
    have e1 := TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{0}) ⊤ v (Opens.mem_top v)
      ((comparison V Z).app G).hom (Weil.ConstantSheafSections.constSection (X := TopCat.of V) A ⊤ a)
    have hu := ConcreteCategory.congr_hom (unit_comp_comparison V Z G) a
    rw [ConcreteCategory.comp_apply] at hu
    have hu' : ((comparison V Z).app G).hom.app (op ⊤)
        (Weil.ConstantSheafSections.constSection (X := TopCat.of V) A ⊤ a) = (pullbackSectionsNat V Z).app G a :=
      hu
    refine (congrArg (fiberStalkSectionsMap (prV V Z) v ((sheafPullback (prZ V Z)).obj G)) e1).trans ?_
    refine (congrArg (fun t ↦ fiberStalkSectionsMap (prV V Z) v ((sheafPullback (prZ V Z)).obj G)
      (TopCat.Presheaf.germ ((pushforwardSheafFunctor (prV V Z)).obj
        ((sheafPullback (prZ V Z)).obj G)).obj ⊤ v trivial t)) hu').trans ?_
    exact fiberStalkSectionsMap_germ_pullbackSections V Z G v a
  have hfun : (⇑(fiberStalkSectionsMap (prV V Z) v ((sheafPullback (prZ V Z)).obj G)) ∘
      ⇑((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} v).map ((comparison V Z).app G).hom)) ∘
        (fun a : A ↦ TopCat.Presheaf.germ
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0}).obj A).obj ⊤ v
            (Opens.mem_top v) (Weil.ConstantSheafSections.constSection (X := TopCat.of V) A ⊤ a)) =
      ⇑((Stacks.Topology.sectionsFunctor (TopCat.of Z)).map
        ((TopCat.SheafCohomology.pullbackAdjunction (i ≫ prZ V Z)).unit.app G ≫
          (TopCat.SheafCohomology.sheafPushforward (i ≫ prZ V Z)).map
            ((TopCat.SheafCohomology.pullbackCompIso (prZ V Z) i).hom.app G))) :=
    funext hpt
  rw [← hfun] at hκ
  exact (Function.Bijective.of_comp_iff _ hs).1 ((Function.Bijective.of_comp_iff' hT _).1 hκ)

/-- `comparison` is an isomorphism for a compact Hausdorff `Z`.
Source: `stalk_comparison_bijective`; Mathlib `TopCat.Presheaf.isIso_of_stalkFunctor_map_iso`,
`CategoryTheory.NatIso.isIso_of_isIso_app`. -/
instance isIso_comparison [CompactSpace Z] [T2Space Z] : IsIso (comparison V Z) := by
  have hG : ∀ G : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0},
      IsIso ((comparison V Z).app G) := by
    intro G
    have : ∀ v : V, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} v).map ((comparison V Z).app G).hom) :=
      fun v ↦ (ConcreteCategory.isIso_iff_bijective _).2 (stalk_comparison_bijective V Z G v)
    exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
      (F := ((constantSheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0}).obj
        ((Stacks.Topology.sectionsFunctor (TopCat.of Z)).obj G) : TopCat.Sheaf AddCommGrpCat.{0} _))
      ((comparison V Z).app G)
  exact NatIso.isIso_of_isIso_app _

/-- **Degree-zero proper base change for the product (input (d1)).** For a compact Hausdorff `Z`, the direct image
along `prV : V × Z → V` of the inverse image along `prZ` is the constant sheaf on global sections:
`prZ⁻¹ ⋙ prV_* ≅ Γ(Z) ⋙ c(V)`. Source: Iversen, *Cohomology of Sheaves*, Universitext (1986), §VII.1 (proper base
change, degree zero; citation not checked against the text); The Stacks Project (2026 online edition), Tag 09V3
(ported `Stacks.Topology.isIso_fiberStalkSectionsMap`); `isIso_comparison`. -/
theorem productPushforwardPullbackIso_nonempty (V Z : Type) [TopologicalSpace V] [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] :
    Nonempty (sheafPullback (prZ V Z) ⋙ pushforwardSheafFunctor (prV V Z) ≅
      Stacks.Topology.sectionsFunctor (TopCat.of Z) ⋙
        constantSheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0}) :=
  ⟨(asIso (comparison V Z)).symm⟩

end Product

end HodgeLean.Foundations.Library.SheafLocalSystem.ProductPushforwardPullback
