module

public import HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedCompEdge
public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFibreDerived
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.SpectralSpaceLimit.CohomologyMapUniqueness
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.ProperBaseChangeAbelian
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.PullbackMap

/-!
# The derived-sections transports are pullback maps (natcomp units N3b, N3c)

Main's choice-free transports of right derived global sections, along a homeomorphism
(`ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo`) and along a map without higher direct
images (`TopologicalSpace.ProperBaseChange.rightDerivedSectionsIsoOfIsZero`), are built from the
ported degreewise Leray comparison. Through unit N3a
(`RightDerivedCompEdge.edge_app_eq_rightDerivedCompObjIso_inv`) that comparison is the inverse of
the edge morphism, and the edge morphism of `(f_*, Γ)` is computed on injective resolutions; this
file identifies both transports with the ported pullback map on right derived sections
`Stacks.Cohomology.SpectralLimit.derivedCohomologyMap`, the map specified by a lift to injective
resolutions (`IsDerivedCohomologyMap`):

* `rightDerivedSectionsIsoOfHomeoEq` (N3b): along `e : T ≅ Z` and `α : e⁻¹^* M ≅ N`, the transport
  is `derivedCohomologyMap e.inv (unit)` followed by `R^qΓ(Z, α)`;
* `rightDerivedSectionsIsoOfIsZeroEq` (N3c): the inverse of the degenerate Leray isomorphism is
  `derivedCohomologyMap f (𝟙)`.

Tools: `derivedCohomologyMap_eq_of_lift` (the specification read at the top opens in the
`Stacks.Topology.sectionsFunctor` spelling, no restriction map), `edge_app_eq_derivedCohomologyMap`
(the edge morphism of `(f_*, Γ_Y)` is the pullback map), and
`preservesInjectiveObjects_sheafPullback_inv` (inverse image along a homeomorphism is an
equivalence, so preserves injective objects).

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the stalk of `R^1 a_* K` is `H^1(C_b; K)` compatibly
with transport). Consumers: unit N4 and `ChartMoveDerived`. No `Sheaf.H` and no per-space choice:
the only choice is the structural `injectiveResolution`/`Classical.choose` of the ported
constructions, each pinned by a uniqueness lemma.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.AbelianColimit (sheafPullback)

namespace HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedSectionsDerivedMap

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

section Helpers

variable {𝒞 : Type*} [Category* 𝒞]

/-- Two lifts agreeing on an augmentation, over variable objects (for use by `exact` where the
objects of interest are only definitionally equal). Source: `CategoryTheory.Category.assoc`. -/
theorem comp_comp_eq_of_aug {W V V' U T : 𝒞} (i : W ⟶ V) (a : V ⟶ V') (r : V' ⟶ T) (u : W ⟶ U)
    (j : U ⟶ V') (m : U ⟶ T) (c : V ⟶ T) (ha : i ≫ a = u ≫ j) (hj : j ≫ r = m)
    (hc : i ≫ c = u ≫ m) : i ≫ a ≫ r = i ≫ c := by
  rw [← Category.assoc, ha, Category.assoc, hj, hc]

/-- Cancelling an isomorphism between two conjugations, over variable objects.
Source: `CategoryTheory.Iso.inv_hom_id_assoc`. -/
theorem comp_inv_comp_hom {X₀ X₁ X Y Z W : 𝒞} (a : X₀ ⟶ X₁) (b : X₁ ⟶ Y) (j : X ≅ Y) (c : Y ⟶ Z)
    (d : Z ⟶ W) : (a ≫ b ≫ j.inv) ≫ j.hom ≫ c ≫ d = a ≫ b ≫ c ≫ d := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Cancelling an isomorphism after a map, over variable objects.
Source: `CategoryTheory.Iso.inv_hom_id_assoc`. -/
theorem comp_inv_hom_comp {X Y Y' W : 𝒞} (a : X ⟶ Y) (j : Y' ≅ Y) (m : Y ⟶ W) :
    (a ≫ j.inv) ≫ j.hom ≫ m = a ≫ m := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Postcomposing with an endomorphism equal to the identity, over variable objects.
Source: `CategoryTheory.Category.comp_id`. -/
theorem comp_eq_self_of_eq_id {X Y : 𝒞} (a : X ⟶ Y) (k : Y ⟶ Y) (h : k = 𝟙 Y) : a ≫ k = a := by
  rw [h, Category.comp_id]

end Helpers

section Spelling

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- Restriction from sections of a pushforward over `⊤` to sections over `⊤` is the identity.
Source: ported `Stacks.Cohomology.SpectralLimit.restrictSections` (definition); Mathlib
`CategoryTheory.Functor.map_id`. -/
theorem restrictSections_top_app (W : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (Stacks.Cohomology.SpectralLimit.restrictSections.{u, u} f ⊤ ⊤ le_top).app W = 𝟙 _ :=
  CategoryTheory.Functor.map_id W.obj (op ⊤)

/-- At the top opens, the map of section complexes of `IsDerivedCohomologyMap` is global sections
applied to the lift.
Source: `restrictSections_top_app`; ported `Stacks.Cohomology.SpectralLimit.sectionsComplexMap_eq_comp`. -/
theorem sectionsComplexMap_top {K : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) ℕ}
    {L : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ}
    (ψ : K ⟶ ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex _).obj L) :
    Stacks.Cohomology.SpectralLimit.sectionsComplexMap.{u, u} f ψ ⊤ ⊤ le_top =
      ((Stacks.Topology.sectionsFunctor Y).mapHomologicalComplex _).map ψ := by
  refine HomologicalComplex.hom_ext _ _ fun k => ?_
  exact (congrArg (fun t => (Stacks.Topology.sectionsFunctor Y).map (ψ.f k) ≫ t)
    (restrictSections_top_app f (L.X k))).trans (Category.comp_id _)

/-- **The pullback map on right derived global sections, read on any lift.** For any injective
resolutions `I` of `G` and `J` of `F` and any lift `ψ : I ⟶ f_* J` of `φ : G ⟶ f_* F`,
`derivedCohomologyMap f φ ⊤ ⊤` is the conjugate of `H(Γ(Y, ψ))` by the identifications of right
derived sections with the homology of `Γ` on `I` and of `Γ ∘ f_*` on `J`.
Source: ported `Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap.eq_derivedCohomologyMap`;
`sectionsComplexMap_top`. -/
theorem derivedCohomologyMap_eq_of_lift
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}}
    (φ : G ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F)
    (I : InjectiveResolution G) (J : InjectiveResolution F)
    (ψ : I.cocomplex ⟶
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex _).obj J.cocomplex)
    (hψ : I.ι.f 0 ≫ ψ.f 0 = φ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map (J.ι.f 0))
    (p : ℕ) :
    Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f φ ⊤ ⊤ le_top p =
      (I.isoRightDerivedObj (Stacks.Topology.sectionsFunctor Y) p).hom ≫
        HomologicalComplex.homologyMap
          (((Stacks.Topology.sectionsFunctor Y).mapHomologicalComplex _).map ψ) p ≫
        (J.isoRightDerivedObj
          (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙ Stacks.Topology.sectionsFunctor Y) p).inv := by
  refine (Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap.eq_derivedCohomologyMap f
    ⟨I, J, ψ, hψ, ?_⟩).symm
  rw [sectionsComplexMap_top]
  rfl

/-- **The edge morphism of `(f_*, Γ_Y)` is the pullback map** `derivedCohomologyMap f (𝟙)` on right
derived global sections.
Source: ported `Stacks.Cohomology.RightDerivedEdge.edge` (definition) and
`Stacks.Cohomology.RightDerivedEdge.ι_f_zero_comp_resolutionComparison`;
`derivedCohomologyMap_eq_of_lift`. -/
theorem edge_app_eq_derivedCohomologyMap (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (n : ℕ) :
    (Stacks.Cohomology.RightDerivedEdge.edge (Stacks.Topology.pushforwardSheafFunctor f)
        (Stacks.Topology.sectionsFunctor Y) n).app F =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f (𝟙 _) ⊤ ⊤ le_top n :=
  (derivedCohomologyMap_eq_of_lift f (𝟙 _) (injectiveResolution _) (injectiveResolution F)
    (Stacks.Cohomology.RightDerivedEdge.resolutionComparison _ F)
    ((Stacks.Cohomology.RightDerivedEdge.ι_f_zero_comp_resolutionComparison _ F).trans
      (Category.id_comp _).symm) n).symm

end Spelling

section Homeomorph

variable {T Z : TopCat.{0}} (e : T ≅ Z)

/-- The inverse image along `e⁻¹` followed by the inverse image along `e` is the identity of
abelian sheaves on `T`. Source: ported Weil `TopCat.SheafCohomology.pullbackCompIso`,
`TopCat.SheafCohomology.pullbackIdIso`. -/
def pullbackInvUnitIso :
    𝟭 (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) ≅
      sheafPullback e.inv ⋙ sheafPullback e.hom :=
  (TopCat.SheafCohomology.pullbackIdIso T).symm ≪≫
    eqToIso (congrArg sheafPullback e.hom_inv_id.symm) ≪≫
    TopCat.SheafCohomology.pullbackCompIso e.inv e.hom

/-- The inverse image along `e` followed by the inverse image along `e⁻¹` is the identity of
abelian sheaves on `Z`. Source: ported Weil `TopCat.SheafCohomology.pullbackCompIso`,
`TopCat.SheafCohomology.pullbackIdIso`. -/
def pullbackInvCounitIso :
    sheafPullback e.hom ⋙ sheafPullback e.inv ≅
      𝟭 (Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) :=
  (TopCat.SheafCohomology.pullbackCompIso e.hom e.inv).symm ≪≫
    eqToIso (congrArg sheafPullback e.inv_hom_id) ≪≫
    TopCat.SheafCohomology.pullbackIdIso Z

/-- Inverse image along a homeomorphism preserves injective objects (it is an equivalence).
Source: `pullbackInvUnitIso`, `pullbackInvCounitIso`; Mathlib
`CategoryTheory.Functor.preservesInjectiveObjects_of_isEquivalence`. -/
theorem preservesInjectiveObjects_sheafPullback_inv : (sheafPullback e.inv).PreservesInjectiveObjects :=
  haveI : (sheafPullback e.inv).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (sheafPullback e.inv) (sheafPullback e.hom)
      (pullbackInvUnitIso e) (pullbackInvCounitIso e)).isEquivalence_functor
  inferInstance

/-- The derived transport of global sections along `e⁻¹` (the right derived transformation of
`ParabolicFibreDerived.sectionsIsoPullbackInv`) is the pullback map along `e⁻¹` at the unit,
followed by the edge morphism of `(e⁻¹^*, Γ_Z)`.
Source: Mathlib `CategoryTheory.InjectiveResolution.rightDerived_app_eq`; ported
`Stacks.Cohomology.RightDerivedEdge.homologyMap_map_eq_of_aug`,
`Stacks.Cohomology.SpectralLimit.exists_lift`; `derivedCohomologyMap_eq_of_lift`. -/
theorem rightDerived_sectionsIsoPullbackInv_app (M : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    (q : ℕ) [(sheafPullback e.inv).Additive] [(sheafPullback e.inv).PreservesInjectiveObjects] :
    (NatTrans.rightDerived (ParabolicFibreDerived.sectionsIsoPullbackInv e).hom q).app M =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap e.inv
          ((TopCat.SheafCohomology.pullbackAdjunction e.inv).unit.app M) ⊤ ⊤ le_top q ≫
        (Stacks.Cohomology.RightDerivedEdge.edge (sheafPullback e.inv)
          (Stacks.Topology.sectionsFunctor Z) q).app M := by
  let I := injectiveResolution M
  let J := injectiveResolution ((sheafPullback e.inv).obj M)
  let φe := Stacks.Cohomology.RightDerivedEdge.resolutionComparison (sheafPullback e.inv) M
  have hφe : J.ι.f 0 ≫ φe.f 0 = (sheafPullback e.inv).map (I.ι.f 0) :=
    Stacks.Cohomology.RightDerivedEdge.ι_f_zero_comp_resolutionComparison (sheafPullback e.inv) M
  obtain ⟨ψ, hψ⟩ := Stacks.Cohomology.SpectralLimit.exists_lift e.inv
    ((TopCat.SheafCohomology.pullbackAdjunction e.inv).unit.app M) I J
  let K := ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.inv).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (((sheafPullback e.inv).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex)
  have hK : ∀ k, Injective (K.X k) := fun k =>
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.inv).injective_obj_of_injective
      ((sheafPullback e.inv).injective_obj_of_injective (I.injective k))
  let g : I.cocomplex ⟶ K := ψ ≫
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.inv).mapHomologicalComplex
      (ComplexShape.up ℕ)).map φe
  let h : I.cocomplex ⟶ K := (NatTrans.mapHomologicalComplex
    (TopCat.SheafCohomology.pullbackAdjunction e.inv).unit (ComplexShape.up ℕ)).app I.cocomplex
  have hw : I.ι.f 0 ≫ g.f 0 = I.ι.f 0 ≫ h.f 0 :=
    comp_comp_eq_of_aug (I.ι.f 0) (ψ.f 0) ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.inv).map (φe.f 0))
      ((TopCat.SheafCohomology.pullbackAdjunction e.inv).unit.app M)
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.inv).map (J.ι.f 0))
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.inv).map ((sheafPullback e.inv).map (I.ι.f 0)))
      ((TopCat.SheafCohomology.pullbackAdjunction e.inv).unit.app (I.cocomplex.X 0)) hψ
      (Stacks.Cohomology.RightDerivedEdge.map_comp_eq_map _ _ _ _ hφe)
      ((TopCat.SheafCohomology.pullbackAdjunction e.inv).unit.naturality (I.ι.f 0))
  have hH := Stacks.Cohomology.RightDerivedEdge.homologyMap_map_eq_of_aug
    (Stacks.Topology.sectionsFunctor T) I hK g h hw q
  have hH' : HomologicalComplex.homologyMap (((Stacks.Topology.sectionsFunctor T).mapHomologicalComplex
        (ComplexShape.up ℕ)).map ψ) q ≫
      HomologicalComplex.homologyMap (((Stacks.Topology.sectionsFunctor T).mapHomologicalComplex
        (ComplexShape.up ℕ)).map (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.inv).mapHomologicalComplex
          (ComplexShape.up ℕ)).map φe)) q =
      HomologicalComplex.homologyMap (((Stacks.Topology.sectionsFunctor T).mapHomologicalComplex
        (ComplexShape.up ℕ)).map h) q := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    exact hH
  rw [InjectiveResolution.rightDerived_app_eq _ I q,
    derivedCohomologyMap_eq_of_lift e.inv _ I J ψ hψ q]
  refine Eq.trans ?_ (comp_inv_comp_hom _ _ (J.isoRightDerivedObj (Stacks.Topology.sectionsFunctor Z) q)
    _ _).symm
  refine congrArg (fun t => (I.isoRightDerivedObj (Stacks.Topology.sectionsFunctor T) q).hom ≫ t) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (fun t => t ≫ (Stacks.Cohomology.RightDerivedEdge.isoRightDerivedObjComp
    (sheafPullback e.inv) (Stacks.Topology.sectionsFunctor Z) I q).inv) ?_
  exact hH'.symm

/-- **N3b.** The derived transport along a homeomorphism `e : T ≅ Z` and `α : e⁻¹^* M ≅ N` is the
pullback map on right derived global sections along `e⁻¹` at the unit, followed by `R^qΓ(Z, α)`.
Source: The Stacks Project (2026 online edition), Lemma 20.11.1 (Tag 01E3, functoriality of
cohomology in the space; citation not checked against the text); ported
`Stacks.Cohomology.SpectralLimit.derivedCohomologyMap`;
`ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo`. -/
def RightDerivedSectionsIsoOfHomeoEq : Prop :=
  ∀ (T Z : TopCat.{0}) (e : T ≅ Z) (M : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    (N : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0})
    (α : (Stacks.Cohomology.AbelianColimit.sheafPullback e.inv).obj M ≅ N) (q : ℕ),
    (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e M N α q).hom =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap e.inv
          ((TopCat.SheafCohomology.pullbackAdjunction e.inv).unit.app M) ⊤ ⊤ le_top q ≫
        ((Stacks.Topology.sectionsFunctor Z).rightDerived q).map α.hom

/-- **N3b holds.**
Source: `RightDerivedCompEdge.edge_app_eq_rightDerivedCompObjIso_inv` (N3a),
`rightDerived_sectionsIsoPullbackInv_app`, `preservesInjectiveObjects_sheafPullback_inv`. -/
theorem rightDerivedSectionsIsoOfHomeoEq : RightDerivedSectionsIsoOfHomeoEq := by
  intro T Z e M N α q
  have := Stacks.Cohomology.AbelianColimit.sheafPullback_additive e.inv
  have := Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteLimits e.inv
  have := Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteColimits e.inv
  have := preservesInjectiveObjects_sheafPullback_inv e
  have hedge := HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedCompEdge.edge_app_eq_rightDerivedCompObjIso_inv
    (sheafPullback e.inv) (Stacks.Topology.sectionsFunctor Z)
    (fun I _ ↦ ParabolicFibreDerived.rightAcyclic_sections_pullback_inv e I) M
    (Functor.rightAcyclic_of_exact _ M) q
  have hkey := rightDerived_sectionsIsoPullbackInv_app e M q
  change (NatTrans.rightDerived (ParabolicFibreDerived.sectionsIsoPullbackInv e).hom q).app M ≫
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (sheafPullback e.inv)
        (Stacks.Topology.sectionsFunctor Z)
        (fun I _ ↦ ParabolicFibreDerived.rightAcyclic_sections_pullback_inv e I) M
        (Functor.rightAcyclic_of_exact _ M) q).hom ≫
      ((Stacks.Topology.sectionsFunctor Z).rightDerived q).map α.hom = _
  rw [hkey, hedge]
  exact comp_inv_hom_comp _ _ _

end Homeomorph

/-- **N3c.** The inverse of the degenerate Leray isomorphism `R^nΓ(X, F) ≅ R^nΓ(Y, f_* F)` (for
`R^q f_* F = 0`, `q > 0`) is the pullback map `derivedCohomologyMap f (𝟙)`. Source: The Stacks
Project (2026 online edition), Lemma 20.13.6 (Tag 01F4 (1), degenerate Leray; citation not checked
against the text); ported Weil `TopologicalSpace.ProperBaseChange.rightDerivedSectionsIsoOfIsZero`.
-/
def RightDerivedSectionsIsoOfIsZeroEq : Prop :=
  ∀ (X Y : TopCat.{0}) (f : X ⟶ Y) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (hF : ∀ q : ℕ, 0 < q → IsZero (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj F)) (n : ℕ),
    (TopologicalSpace.ProperBaseChange.rightDerivedSectionsIsoOfIsZero f F hF n).inv =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f (𝟙 _) ⊤ ⊤ le_top n

/-- **N3c holds.**
Source: `RightDerivedCompEdge.edge_app_eq_rightDerivedCompObjIso_inv` (N3a),
`edge_app_eq_derivedCohomologyMap`; Mathlib `CategoryTheory.NatTrans.rightDerived_id`. -/
theorem rightDerivedSectionsIsoOfIsZeroEq : RightDerivedSectionsIsoOfIsZeroEq := by
  intro X Y f F hF n
  have hedge := HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedCompEdge.edge_app_eq_rightDerivedCompObjIso_inv
    (Stacks.Topology.pushforwardSheafFunctor f) (Stacks.Topology.sectionsFunctor Y)
    (fun I _ ↦ TopologicalSpace.ProperBaseChange.rightAcyclic_sections_pushforward_of_injective f I) F
    ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ F).2 hF) n
  have hid : (NatTrans.rightDerived (TopologicalSpace.ProperBaseChange.pushforwardCompSectionsIso f).hom
      n).app F = 𝟙 _ := by
    have h0 : (NatTrans.rightDerived (𝟙 (Stacks.Topology.pushforwardSheafFunctor f ⋙
        Stacks.Topology.sectionsFunctor Y)) n).app F = 𝟙 _ := by
      rw [NatTrans.rightDerived_id]
      rfl
    exact h0
  change (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso
      (Stacks.Topology.pushforwardSheafFunctor f) (Stacks.Topology.sectionsFunctor Y)
      (fun I _ ↦ TopologicalSpace.ProperBaseChange.rightAcyclic_sections_pushforward_of_injective f I) F
      ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ F).2 hF) n).inv ≫
    (NatTrans.rightDerived (TopologicalSpace.ProperBaseChange.pushforwardCompSectionsIso f).hom
      n).app F = _
  refine (comp_eq_self_of_eq_id _ _ hid).trans ?_
  rw [← hedge]
  exact edge_app_eq_derivedCohomologyMap f F n

end HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedSectionsDerivedMap

end
