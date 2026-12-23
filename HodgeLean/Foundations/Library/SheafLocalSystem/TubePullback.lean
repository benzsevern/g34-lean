module

public import HodgeLean.Foundations.Library.SheafLocalSystem.TubePullbackDerived
public import HodgeLean.Foundations.Library.SheafLocalSystem.HigherDirectImageOpen
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Modules.PullbackUnderlyingSheaf

@[expose] public section

/-!
# The tube pullback over a parabolic chart (track F-PBC, step 3 of the fpbc3 route)

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the stalk of `R¹a_*K` is the cohomology of the fibre; proper base
change for the family of curves is taken as standard there).

Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (a trivialization over `V` serves
every point of `V`; checked against source); The Stacks Project (2026 online edition), Tag 09V5 (proper base
change) and Tag 05T2 (the comparison `R(G ∘ F) ⟶ RG ∘ RF`; neither citation checked against the text).

For a chart `C : ParabolicChart π D 𝒱 s` let `T = π⁻¹(V)` be its tube, `g : T → Z` the model coordinate
`t ↦ pr_Z(φ t)` (`tubeProj`), `ρ` the restriction of abelian sheaves to the open `T` (`tubeRestrict`), and for `x ∈ V`
let `s_x : π⁻¹(x) → T` be the inclusion of the fibre (`fibreToTube`), so that `g ∘ s_x` is the re-centred chart's
`fiberIso` (`fibreToTube_comp_tubeProj`, by definition).

* `tubeNat`, `tubeMor : g^*(j_*𝒱_Z) ⟶ ρ(j_*𝒱)`: the tube copy of `ParabolicChart.fiberMor` (extension through the chart,
  read on `T`);
* `tubeSectionsNat`: `Γ(T, ρ(-)) ⟶ Γ(V, π_*(-))`, the identification of the two opens of `X`;
* `rightAcyclic_tubeRestrict_of_injective`: injective sheaves stay `Γ(T, -)`-acyclic after `ρ` (they are flasque);
* `tubePullback C q : R^qΓ(Z, j_*𝒱_Z) ⟶ R^q(Γ(V, -) ∘ π_*)(j_*𝒱)`: the derived pullback along `g`
  (`TubePullbackDerived.derivedPullback`), `R^qΓ(T, -)` of `tubeMor`, the inverse of the ported comparison for
  `ρ ⋙ Γ(T, -)`, and `R^q` of `tubeSectionsNat`;
* `tubeSectionsNat_comp_tubeRestriction`: `tubeSectionsNat` followed by the tube restriction to the fibre is the
  global sections over `T` of the unit along `s_x`, followed by the mate `tubeFibreMate : ρ ⋙ s_x^* ⟶ ι_x^*`;
* `tube_fiberMor`: `tubeMor` pulled back along `s_x`, followed by the mate, is the re-centred chart's `fiberMor`;
* `fiberMor_model_identity`: the derived pullback along `fiberIso.hom`, `R^qΓ` of `fiberMor`, then main's
  `fiberDerivedModelIso`, is the identity;
* `tubePullback_comp_tubeFibre`: `tubePullback C q` followed by the tube restriction to the fibre at `x ∈ V` and the
  re-centred model identification is the identity;
* `tubePullbackSection`, `tubeFibreClasses`, `locallyConstantOnChartsDerived`: `TubePullbackSection`,
  hence `TubeFibreClasses` and `LocallyConstantOnChartsDerived`, for every parabolic family.

No choice: every map is a composite of named natural transformations, adjunction units and counits, and the ported
comparison factors.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology HodgeLean.Foundations.Program
open Stacks.Cohomology.AbelianColimit (sheafPullback)

namespace HodgeLean.Foundations.Library.SheafLocalSystem.TubePullback

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Generic

/-- Restricting a section, then mapping it by the unit of the inverse image and restricting again, is mapping it by the
unit and restricting once.
Source: ported Stacks `Stacks.Topology.ambientSection_map`, `Stacks.Topology.ambientSection_eq`. -/
theorem unit_restrict {T₁ T₂ : TopCat.{0}} (f : T₁ ⟶ T₂)
    (F : Sheaf (Opens.grothendieckTopology T₂) AddCommGrpCat.{0}) {U U' : Opens T₂} {V : Opens T₁}
    (hUU' : U' ≤ U) (hV' : V ≤ (Opens.map f).obj U') (hV : V ≤ (Opens.map f).obj U) :
    F.obj.map (homOfLE hUU').op ≫ ((TopCat.SheafCohomology.pullbackAdjunction f).unit.app F).hom.app (op U') ≫
        ((sheafPullback f).obj F).obj.map (homOfLE hV').op =
      ((TopCat.SheafCohomology.pullbackAdjunction f).unit.app F).hom.app (op U) ≫
        ((sheafPullback f).obj F).obj.map (homOfLE hV).op := by
  have h := Stacks.Topology.ambientSection_map f F (homOfLE hUU') hV' hV
  rw [Stacks.Topology.ambientSection_eq f F hV', Stacks.Topology.ambientSection_eq f F hV] at h
  exact h

/-- The identity law of the derived pullback along a map equal to the identity.
Source: `TubePullbackDerived.derivedPullback_id`. -/
theorem derivedPullback_eqToHom_id {Z : TopCat.{0}} (k : Z ⟶ Z) (hk : k = 𝟙 Z)
    (N : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) (n : ℕ) :
    TubePullbackDerived.derivedPullback k N n ≫
        ((Stacks.Topology.sectionsFunctor Z).rightDerived n).map
          (eqToHom (congrArg (fun k' ↦ (sheafPullback k').obj N) hk) ≫
            (TopCat.SheafCohomology.pullbackIdIso Z).hom.app N) =
      𝟙 _ := by
  subst hk
  rw [eqToHom_refl, Category.id_comp]
  exact TubePullbackDerived.derivedPullback_id Z N n

end Generic

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {π : C(X, S)} {D : Set X}
  {𝒱 : d1_LocalSystem ↥(Dᶜ : Set X)} {s : S}

section Model

variable [LocallyPathConnectedSpace S]

/-- Main's `fiberDerivedModelIso` reads as the derived pullback along `fiberIso.inv` followed by `R^qΓ(Z, -)` of
`modelPullbackIso`.
Source: `ParabolicFibreDerived.ParabolicChartDerived.fiberDerivedModelIso`,
`ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo` (definitions); `TubePullbackDerived.sectionsIsoPullbackInv_hom`,
`TubePullbackDerived.rightDerivedCompObjIso_hom_eq_hom`. -/
theorem fiberDerivedModelIso_hom (C : ParabolicChart π D 𝒱 s) (q : ℕ) :
    (ParabolicFibreDerived.ParabolicChartDerived.fiberDerivedModelIso C q).hom =
      TubePullbackDerived.derivedPullback C.fiberIso.inv
          ((Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) s)).obj
            (complementPushforward D 𝒱)) q ≫
        ((Stacks.Topology.sectionsFunctor (TopCat.of C.Z)).rightDerived q).map
          (ParabolicFibreDerived.ParabolicChartDerived.modelPullbackIso C).hom := by
  unfold ParabolicFibreDerived.ParabolicChartDerived.fiberDerivedModelIso
    ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo
  rw [Iso.trans_hom, Iso.trans_hom, TubePullbackDerived.rightDerivedCompObjIso_hom_eq_hom]
  unfold TubePullbackDerived.derivedPullback
  rw [Category.assoc]
  rfl

/-- **The model fibre identity.** The derived pullback along `fiberIso.hom`, then `R^qΓ` of `fiberMor`, then main's
`fiberDerivedModelIso`, is the identity of `R^qΓ(Z, j_*𝒱_Z)`.
Source: `TubePullbackDerived.derivedPullback_naturality`, `TubePullbackDerived.derivedPullback_comp`,
`derivedPullback_eqToHom_id`; `ParabolicFibreDerived.ParabolicChartDerived.modelPullbackIso` (definition). -/
theorem fiberMor_model_identity (C : ParabolicChart π D 𝒱 s) (q : ℕ) :
    TubePullbackDerived.derivedPullback C.fiberIso.hom (complementPushforward C.DZ C.𝒱Z) q ≫
        ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) s))).rightDerived
          q).map C.fiberMor ≫
        (ParabolicFibreDerived.ParabolicChartDerived.fiberDerivedModelIso C q).hom =
      𝟙 _ := by
  have hα : (TopCat.SheafCohomology.pullbackCompIso C.fiberIso.hom C.fiberIso.inv).hom.app
        (complementPushforward C.DZ C.𝒱Z) ≫ (sheafPullback C.fiberIso.inv).map C.fiberMor ≫
        (ParabolicFibreDerived.ParabolicChartDerived.modelPullbackIso C).hom =
      eqToHom (congrArg (fun k ↦ (sheafPullback k).obj (complementPushforward C.DZ C.𝒱Z)) C.fiberIso.inv_hom_id) ≫
        (TopCat.SheafCohomology.pullbackIdIso _).hom.app (complementPushforward C.DZ C.𝒱Z) := by
    have hdef : (ParabolicFibreDerived.ParabolicChartDerived.modelPullbackIso C).hom =
        (sheafPullback C.fiberIso.inv).map (inv C.fiberMor) ≫
          (TopCat.SheafCohomology.pullbackCompIso C.fiberIso.hom C.fiberIso.inv).inv.app
            (complementPushforward C.DZ C.𝒱Z) ≫
          eqToHom (congrArg (fun k ↦ (sheafPullback k).obj (complementPushforward C.DZ C.𝒱Z))
            C.fiberIso.inv_hom_id) ≫
          (TopCat.SheafCohomology.pullbackIdIso _).hom.app (complementPushforward C.DZ C.𝒱Z) :=
      rfl
    rw [hdef, ← Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.hom_inv_id_app_assoc]
  rw [fiberDerivedModelIso_hom,
    reassoc_of% (TubePullbackDerived.derivedPullback_naturality C.fiberIso.inv C.fiberMor q),
    reassoc_of% (TubePullbackDerived.derivedPullback_comp C.fiberIso.hom C.fiberIso.inv
      (complementPushforward C.DZ C.𝒱Z) q),
    ← Functor.map_comp, ← Functor.map_comp, hα]
  exact derivedPullback_eqToHom_id _ C.fiberIso.inv_hom_id _ q

end Model

section Tube

variable (C : ParabolicChart π D 𝒱 s)

/-- The tube `π⁻¹(V)` of a chart.
Source: `ParabolicChartData.φ` (its domain). -/
abbrev tube : Set X := π ⁻¹' (C.V : Set S)

/-- The inclusion of the tube.
Source: Ported Stacks `Stacks.subsetInclusion`. -/
abbrev tubeι : TopCat.of ↥(tube C) ⟶ TopCat.of X := Stacks.subsetInclusion (TopCat.of X) (tube C)

/-- The tube is open.
Source: Mathlib `IsOpen.isOpenEmbedding_subtypeVal`. -/
theorem isOpenEmbedding_tubeι : IsOpenEmbedding (tubeι C) :=
  (C.V.isOpen.preimage π.continuous).isOpenEmbedding_subtypeVal

/-- Restriction of abelian sheaves to the tube (sections over `W ⊆ T` are sections over `W ⊆ X`).
Source: `HigherDirectImageOpen.openRestriction`. -/
abbrev tubeRestrict :
    Sheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0} ⥤
      Sheaf (Opens.grothendieckTopology (TopCat.of ↥(tube C))) AddCommGrpCat.{0} :=
  HigherDirectImageOpen.openRestriction (isOpenEmbedding_tubeι C)

/-- Restriction to the tube is additive.
Source: `HigherDirectImageOpen.openRestriction_additive`. -/
instance tubeRestrict_additive : (tubeRestrict C).Additive :=
  HigherDirectImageOpen.openRestriction_additive (isOpenEmbedding_tubeι C)

/-- Restriction to the tube preserves finite limits.
Source: `HigherDirectImageOpen.openRestriction_preservesFiniteLimits`. -/
instance tubeRestrict_preservesFiniteLimits : PreservesFiniteLimits (tubeRestrict C) :=
  HigherDirectImageOpen.openRestriction_preservesFiniteLimits (isOpenEmbedding_tubeι C)

/-- Restriction to the tube preserves finite colimits.
Source: `HigherDirectImageOpen.openRestriction_preservesFiniteColimits`. -/
instance tubeRestrict_preservesFiniteColimits : PreservesFiniteColimits (tubeRestrict C) :=
  HigherDirectImageOpen.openRestriction_preservesFiniteColimits (isOpenEmbedding_tubeι C)

/-- The model coordinate on the tube, `t ↦ pr_Z(φ t)`.
Source: `ParabolicChartData.φ`. -/
def tubeProj : TopCat.of ↥(tube C) ⟶ TopCat.of C.Z :=
  TopCat.ofHom ⟨fun t ↦ (C.φ t).2, continuous_snd.comp C.φ.continuous⟩

/-- The inclusion of the fibre over a point of `V` into the tube.
Source: `ParabolicChart.mem_V_of_mem_fiber` (of the re-centred chart). -/
def fibreToTube (x : S) (hx : x ∈ C.V) :
    TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x) ⟶ TopCat.of ↥(tube C) :=
  TopCat.ofHom ⟨fun y ↦ ⟨y.1, (C.recenter x hx).mem_V_of_mem_fiber y⟩, continuous_subtype_val.subtype_mk _⟩

/-- **The slice identity**: the model coordinate on the fibre over `x ∈ V` is the re-centred chart's `fiberIso`.
Source: `fibreToTube`, `tubeProj`, `ParabolicChart.fiberIso` (definitions). -/
theorem fibreToTube_comp_tubeProj (x : S) (hx : x ∈ C.V) :
    fibreToTube C x hx ≫ tubeProj C = (C.recenter x hx).fiberIso.hom :=
  rfl

/-- The fibre inclusion factors through the tube.
Source: `fibreToTube` (definition). -/
theorem fibreToTube_comp_tubeι (x : S) (hx : x ∈ C.V) :
    fibreToTube C x hx ≫ tubeι C = ParabolicChart.fiberι π x :=
  rfl

/-- The open `π⁻¹(V)` of `X` lies in the image of the tube.
Source: `tube` (definition). -/
theorem tube_le : (Opens.map (TopCat.ofHom π)).obj C.V ≤ (isOpenEmbedding_tubeι C).functor.obj ⊤ :=
  fun x hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩

/-- The image in `X` of `g⁻¹W'` lies in `φ⁻¹(V × W')`.
Source: `ParabolicChart.chartOpen` (definition). -/
theorem tubeOpens_le (W : Opens C.Z) :
    (isOpenEmbedding_tubeι C).functor.obj ((Opens.map (tubeProj C)).obj W) ≤ C.chartOpen W := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t.2, ht⟩

/-- The comparison of the two functors `Opens Z ⥤ Opens X`, `W' ↦ φ⁻¹(V × W')` and `W' ↦ ι_T(g⁻¹W')`.
Source: `tubeOpens_le`. -/
def tubeOpensNat : C.chartOpenFunctor.op ⟶ (Opens.map (tubeProj C) ⋙ (isOpenEmbedding_tubeι C).functor).op where
  app W := (homOfLE (tubeOpens_le C W.unop)).op
  naturality _ _ _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- The morphism `j_*𝒱_Z ⟶ g_*(ρ(j_*𝒱))` on the model fibre: extend a section through the chart, then read it on the
tube.
Source: `ParabolicChart.extNat`; `tubeOpensNat`. -/
def tubeNat : (complementPushforward C.DZ C.𝒱Z).obj ⟶
    ((TopCat.SheafCohomology.sheafPushforward (tubeProj C)).obj
      ((tubeRestrict C).obj (complementPushforward D 𝒱))).obj :=
  C.extNat ≫ Functor.whiskerRight (tubeOpensNat C) (complementPushforward D 𝒱).obj

/-- **The tube sheaf morphism** `g^*(j_*𝒱_Z) ⟶ ρ(j_*𝒱)`, the tube copy of `ParabolicChart.fiberMor`.
Source: F1 `TopCat.SheafCohomology.pullbackAdjunction` (adjoint of `tubeNat`). -/
def tubeMor : (sheafPullback (tubeProj C)).obj (complementPushforward C.DZ C.𝒱Z) ⟶
    (tubeRestrict C).obj (complementPushforward D 𝒱) :=
  ((TopCat.SheafCohomology.pullbackAdjunction (tubeProj C)).homEquiv _ _).symm (ObjectProperty.homMk (tubeNat C))

/-- Global sections over the tube of `ρ A` are the sections of `A` over `π⁻¹(V)`.
Source: `tube_le`; Mathlib `CategoryTheory.NatTrans.naturality`. -/
def tubeSectionsNat :
    tubeRestrict C ⋙ Stacks.Topology.sectionsFunctor (TopCat.of ↥(tube C)) ⟶
      Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom π) ⋙ ProperBaseChangeTube.sectionsOver C.V where
  app A := A.obj.map (homOfLE (tube_le C)).op
  naturality _ _ φ := (φ.hom.naturality _).symm

/-- Injective abelian sheaves on `X` stay acyclic for global sections over the tube after restriction: they are flasque.
Source: The Stacks Project (2026 online edition), Tag 09SY (ported
`Stacks.Cohomology.FlasqueAbelian.rightAcyclic_abSections_of_isFlasque`); ported `Stacks.Topology.isFlasque_of_injective`. -/
theorem rightAcyclic_tubeRestrict_of_injective
    (I : Sheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}) [Injective I] :
    (Stacks.Topology.sectionsFunctor (TopCat.of ↥(tube C))).rightAcyclic ((tubeRestrict C).obj I) := by
  have hI : TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (X := TopCat.of X) I :=
    Stacks.Topology.isFlasque_of_injective I
  have hJ : TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (X := TopCat.of ↥(tube C)) ((tubeRestrict C).obj I) :=
    ⟨fun {_ _} i ↦ hI.epi ((isOpenEmbedding_tubeι C).functor.map i.unop).op⟩
  exact Stacks.Cohomology.FlasqueAbelian.rightAcyclic_abSections_of_isFlasque ⊤ _ hJ

/-- **The tube pullback.** `R^qΓ(Z, j_*𝒱_Z) ⟶ R^q(Γ(V, -) ∘ π_*)(j_*𝒱)`: the derived pullback along `g`, `R^qΓ(T, -)`
of `tubeMor`, the inverse of the comparison for `ρ ⋙ Γ(T, -)`, and `R^q` of `tubeSectionsNat`.
Source: `TubePullbackDerived.derivedPullback`, `tubeMor`, `tubeSectionsNat`; ported
`Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso` (The Stacks Project, Tag 015M). -/
def tubePullback (q : ℕ) :
    ((Stacks.Topology.sectionsFunctor (TopCat.of C.Z)).rightDerived q).obj (complementPushforward C.DZ C.𝒱Z) ⟶
      ((Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom π) ⋙ ProperBaseChangeTube.sectionsOver C.V).rightDerived
        q).obj (complementPushforward D 𝒱) :=
  TubePullbackDerived.derivedPullback (tubeProj C) (complementPushforward C.DZ C.𝒱Z) q ≫
    ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(tube C))).rightDerived q).map (tubeMor C) ≫
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (tubeRestrict C)
      (Stacks.Topology.sectionsFunctor (TopCat.of ↥(tube C)))
      (fun I _ ↦ rightAcyclic_tubeRestrict_of_injective C I) (complementPushforward D 𝒱)
      (Functor.rightAcyclic_of_exact _ _) q).inv ≫
    (NatTrans.rightDerived (tubeSectionsNat C) q).app (complementPushforward D 𝒱)

section Fibre

variable (x : S) (hx : x ∈ C.V)

/-- Restriction to the fibre over `x` is additive (the ported instance is keyed on a variable space, which a goal at
`TopCat.of X` does not reach).
Source: ported `Stacks.Topology.restrictionFunctor_additive`. -/
instance fibreRestriction_additive :
    (Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)).Additive :=
  Stacks.Topology.restrictionFunctor_additive _

/-- Restriction to the fibre over `x` preserves finite limits.
Source: ported `Stacks.Topology.restrictionFunctor_preservesFiniteLimits`. -/
instance fibreRestriction_preservesFiniteLimits :
    PreservesFiniteLimits
      (Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)) :=
  Stacks.Topology.restrictionFunctor_preservesFiniteLimits _

/-- Restriction to the fibre over `x` preserves finite colimits.
Source: ported `Stacks.Topology.restrictionFunctor_preservesFiniteColimits`. -/
instance fibreRestriction_preservesFiniteColimits :
    PreservesFiniteColimits
      (Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)) :=
  Stacks.Topology.restrictionFunctor_preservesFiniteColimits _

/-- The inverse image along `s_x` is additive.
Source: ported `Stacks.Cohomology.AbelianColimit.sheafPullback_additive`. -/
instance fibreToTube_additive : (sheafPullback (fibreToTube C x hx)).Additive :=
  Stacks.Cohomology.AbelianColimit.sheafPullback_additive _

/-- The inverse image along `s_x` preserves finite limits.
Source: ported `Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteLimits`. -/
instance fibreToTube_preservesFiniteLimits : PreservesFiniteLimits (sheafPullback (fibreToTube C x hx)) :=
  Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteLimits _

/-- The inverse image along `s_x` preserves finite colimits.
Source: ported `Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteColimits`. -/
instance fibreToTube_preservesFiniteColimits : PreservesFiniteColimits (sheafPullback (fibreToTube C x hx)) :=
  Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteColimits _

/-- A point of the fibre in `s_x⁻¹W` lies in the image of `W` (as a point of `X`).
Source: `fibreToTube_comp_tubeι`. -/
theorem fibre_le_tube (W : Opens ↥(TopCat.of ↥(tube C))) :
    (Opens.map (fibreToTube C x hx)).obj W ≤
      (Opens.map (ParabolicChart.fiberι π x)).obj ((isOpenEmbedding_tubeι C).functor.obj W) :=
  fun y hy ↦ ⟨fibreToTube C x hx y, hy, rfl⟩

/-- The comparison of the two functors `Opens T ⥤ Opens π⁻¹(x)`, `W ↦ ι_x⁻¹(ι_T W)` and `W ↦ s_x⁻¹W`.
Source: `fibre_le_tube`. -/
def fibreOpensNat :
    ((isOpenEmbedding_tubeι C).functor ⋙ Opens.map (ParabolicChart.fiberι π x)).op ⟶
      (Opens.map (fibreToTube C x hx)).op where
  app W := (homOfLE (fibre_le_tube C x hx W.unop)).op
  naturality _ _ _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- Restricting a direct image along `ι_x` to the tube maps to the direct image along `s_x`.
Source: `fibreOpensNat`; Mathlib `fullyFaithfulSheafToPresheaf`. -/
def fibreRestrictNat :
    TopCat.SheafCohomology.sheafPushforward (ParabolicChart.fiberι π x) ⋙ tubeRestrict C ⟶
      TopCat.SheafCohomology.sheafPushforward (fibreToTube C x hx) where
  app G := ObjectProperty.homMk (Functor.whiskerRight (fibreOpensNat C x hx) G.obj)
  naturality {G G'} φ := by
    apply (fullyFaithfulSheafToPresheaf _ _).map_injective
    refine NatTrans.ext (funext fun W ↦ ?_)
    exact (φ.hom.naturality _).symm

/-- The map `ρ ⟶ s_{x*} ∘ ι_x^*`: the unit along `ι_x`, restricted to the tube, then `fibreRestrictNat`.
Source: F1 `TopCat.SheafCohomology.pullbackAdjunction` (unit); `fibreRestrictNat`. -/
def tubeToFibre :
    tubeRestrict C ⟶
      Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x) ⋙
        TopCat.SheafCohomology.sheafPushforward (fibreToTube C x hx) :=
  Functor.whiskerRight (TopCat.SheafCohomology.pullbackAdjunction (ParabolicChart.fiberι π x)).unit
      (tubeRestrict C) ≫
    Functor.whiskerLeft (sheafPullback (ParabolicChart.fiberι π x)) (fibreRestrictNat C x hx)

/-- The mate `ρ ⋙ s_x^* ⟶ ι_x^*` of `tubeToFibre`.
Source: F1 `TopCat.SheafCohomology.pullbackAdjunction` (counit); `tubeToFibre`. -/
def tubeFibreMate :
    tubeRestrict C ⋙ sheafPullback (fibreToTube C x hx) ⟶
      Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x) :=
  Functor.whiskerRight (tubeToFibre C x hx) (sheafPullback (fibreToTube C x hx)) ≫
    Functor.whiskerLeft
      (Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x))
      (TopCat.SheafCohomology.pullbackAdjunction (fibreToTube C x hx)).counit

/-- The unit along `s_x` followed by `tubeFibreMate` is `tubeToFibre`.
Source: Mathlib `CategoryTheory.Adjunction.homEquiv_unit`, `CategoryTheory.Adjunction.homEquiv_counit`. -/
theorem unit_tubeFibreMate (A : Sheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}) :
    (TopCat.SheafCohomology.pullbackAdjunction (fibreToTube C x hx)).unit.app ((tubeRestrict C).obj A) ≫
        (TopCat.SheafCohomology.sheafPushforward (fibreToTube C x hx)).map ((tubeFibreMate C x hx).app A) =
      (tubeToFibre C x hx).app A :=
  ((TopCat.SheafCohomology.pullbackAdjunction (fibreToTube C x hx)).homEquiv _ _).apply_symm_apply
    ((tubeToFibre C x hx).app A)

/-- **Restriction from the tube to the fibre through the tube.** `tubeSectionsNat` followed by the tube restriction to
the fibre over `x` is the global sections over `T` of the unit along `s_x`, followed by the mate.
Source: `ProperBaseChangeTube.tubeRestriction_app_apply`; ported Stacks `Stacks.Topology.ambientSection_map`,
`Stacks.Topology.ambientSection_eq`; `unit_tubeFibreMate`. -/
theorem tubeSectionsNat_comp_tubeRestriction :
    tubeSectionsNat C ≫ ProperBaseChangeTube.tubeRestriction (TopCat.ofHom π) C.V x hx =
      Functor.whiskerLeft (tubeRestrict C) (TubePullbackDerived.sectionsPullbackNat (fibreToTube C x hx)) ≫
        Functor.whiskerRight (tubeFibreMate C x hx)
          (Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))) := by
  refine NatTrans.ext (funext fun A ↦ ?_)
  have hle : (⊤ : Opens ↥(TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))) ≤
      (Opens.map (ParabolicChart.fiberι π x)).obj ((Opens.map (TopCat.ofHom π)).obj C.V) :=
    fun y _ ↦ (C.recenter x hx).mem_V_of_mem_fiber y
  have hle' : (⊤ : Opens ↥(TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))) ≤
      (Opens.map (ParabolicChart.fiberι π x)).obj ((isOpenEmbedding_tubeι C).functor.obj ⊤) :=
    fun y _ ↦ ⟨fibreToTube C x hx y, trivial, rfl⟩
  have hτ : (ProperBaseChangeTube.tubeRestriction (TopCat.ofHom π) C.V x hx).app A =
      Stacks.Topology.ambientSection (ParabolicChart.fiberι π x) A hle :=
    ConcreteCategory.hom_ext _ _ fun t ↦
      ProperBaseChangeTube.tubeRestriction_app_apply (TopCat.ofHom π) C.V x hx A t
  have h1 := Stacks.Topology.ambientSection_map (ParabolicChart.fiberι π x) A (homOfLE (tube_le C)) hle hle'
  have h3 := congrArg (Stacks.Topology.sectionsFunctor (TopCat.of ↥(tube C))).map (unit_tubeFibreMate C x hx A)
  exact (congrArg ((tubeSectionsNat C).app A ≫ ·) hτ).trans
    (h1.trans ((Stacks.Topology.ambientSection_eq (ParabolicChart.fiberι π x) A hle').trans
      (h3.symm.trans ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(tube C))).map_comp _ _))))

/-- `tubeNat` followed by `g_*` of `tubeToFibre` is the re-centred chart's `fiberNat` (presheaf form).
Source: `unit_restrict`; `ParabolicChart.fiberNat` (definition). -/
theorem tubeNat_comp :
    tubeNat C ≫ ((TopCat.SheafCohomology.sheafPushforward (tubeProj C)).map
        ((tubeToFibre C x hx).app (complementPushforward D 𝒱))).hom =
      (C.recenter x hx).fiberNat := by
  refine NatTrans.ext (funext fun W ↦ ?_)
  have key := unit_restrict (ParabolicChart.fiberι π x) (complementPushforward D 𝒱) (tubeOpens_le C W.unop)
    (fibre_le_tube C x hx ((Opens.map (tubeProj C)).obj W.unop)) ((C.recenter x hx).map_chartOpen_eq W.unop).le
  exact (Category.assoc _ _ _).trans (congrArg (C.extNat.app W ≫ ·) key)

/-- `tubeNat` followed by `g_*` of `tubeToFibre` is the re-centred chart's `fiberNat` (sheaf form).
Source: `tubeNat_comp`; Mathlib `CategoryTheory.Sheaf.hom_ext`. -/
theorem tubeNat_sheaf :
    ObjectProperty.homMk (tubeNat C) ≫ (TopCat.SheafCohomology.sheafPushforward (tubeProj C)).map
        ((tubeToFibre C x hx).app (complementPushforward D 𝒱)) =
      ObjectProperty.homMk (C.recenter x hx).fiberNat :=
  Sheaf.hom_ext (tubeNat_comp C x hx)

/-- **The tube morphism restricts to the fibre morphism.** `tubeMor` pulled back along `s_x`, followed by the mate, is
the re-centred chart's `fiberMor` (through `pullbackCompIso` and the slice identity).
Source: F1 `TopCat.SheafCohomology.pullbackCompIso_unit`; Mathlib `CategoryTheory.Adjunction.unit_naturality`;
`unit_tubeFibreMate`, `tubeNat_sheaf`. -/
theorem tube_fiberMor :
    (TopCat.SheafCohomology.pullbackCompIso (tubeProj C) (fibreToTube C x hx)).hom.app
        (complementPushforward C.DZ C.𝒱Z) ≫ (sheafPullback (fibreToTube C x hx)).map (tubeMor C) ≫
        (tubeFibreMate C x hx).app (complementPushforward D 𝒱) =
      (C.recenter x hx).fiberMor := by
  have hn := (TopCat.SheafCohomology.pullbackAdjunction (fibreToTube C x hx)).unit_naturality (tubeMor C)
  have h1 : (TopCat.SheafCohomology.pullbackAdjunction (fibreToTube C x hx)).unit.app
        ((sheafPullback (tubeProj C)).obj (complementPushforward C.DZ C.𝒱Z)) ≫
        (TopCat.SheafCohomology.sheafPushforward (fibreToTube C x hx)).map
          ((sheafPullback (fibreToTube C x hx)).map (tubeMor C) ≫
            (tubeFibreMate C x hx).app (complementPushforward D 𝒱)) =
      tubeMor C ≫ (tubeToFibre C x hx).app (complementPushforward D 𝒱) :=
    ((congrArg ((TopCat.SheafCohomology.pullbackAdjunction (fibreToTube C x hx)).unit.app
        ((sheafPullback (tubeProj C)).obj (complementPushforward C.DZ C.𝒱Z)) ≫ ·)
      ((TopCat.SheafCohomology.sheafPushforward (fibreToTube C x hx)).map_comp
        ((sheafPullback (fibreToTube C x hx)).map (tubeMor C))
        ((tubeFibreMate C x hx).app (complementPushforward D 𝒱)))).trans (Category.assoc _ _ _).symm).trans
    ((congrArg (· ≫ (TopCat.SheafCohomology.sheafPushforward (fibreToTube C x hx)).map
        ((tubeFibreMate C x hx).app (complementPushforward D 𝒱))) hn).trans
      ((Category.assoc _ _ _).trans
        (congrArg (tubeMor C ≫ ·) (unit_tubeFibreMate C x hx (complementPushforward D 𝒱)))))
  have h2 : (TopCat.SheafCohomology.pullbackAdjunction (tubeProj C)).unit.app (complementPushforward C.DZ C.𝒱Z) ≫
        (TopCat.SheafCohomology.sheafPushforward (tubeProj C)).map (tubeMor C) =
      ObjectProperty.homMk (tubeNat C) :=
    Equiv.apply_symm_apply ((TopCat.SheafCohomology.pullbackAdjunction (tubeProj C)).homEquiv _ _)
      (ObjectProperty.homMk (tubeNat C))
  have hc := TopCat.SheafCohomology.pullbackCompIso_unit (tubeProj C) (fibreToTube C x hx)
    (complementPushforward C.DZ C.𝒱Z)
  apply ((TopCat.SheafCohomology.pullbackAdjunction (fibreToTube C x hx ≫ tubeProj C)).homEquiv _ _).injective
  have hR : ((TopCat.SheafCohomology.pullbackAdjunction (fibreToTube C x hx ≫ tubeProj C)).homEquiv
        (complementPushforward C.DZ C.𝒱Z)
        ((Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)).obj
          (complementPushforward D 𝒱))) (C.recenter x hx).fiberMor =
      ObjectProperty.homMk (C.recenter x hx).fiberNat :=
    Equiv.apply_symm_apply ((TopCat.SheafCohomology.pullbackAdjunction (C.recenter x hx).fiberIso.hom).homEquiv _ _) _
  refine Eq.trans ?_ hR.symm
  exact ((congrArg ((TopCat.SheafCohomology.pullbackAdjunction (fibreToTube C x hx ≫ tubeProj C)).unit.app
        (complementPushforward C.DZ C.𝒱Z) ≫ ·)
      ((TopCat.SheafCohomology.sheafPushforward (fibreToTube C x hx ≫ tubeProj C)).map_comp
        ((TopCat.SheafCohomology.pullbackCompIso (tubeProj C) (fibreToTube C x hx)).hom.app
          (complementPushforward C.DZ C.𝒱Z))
        ((sheafPullback (fibreToTube C x hx)).map (tubeMor C) ≫
          (tubeFibreMate C x hx).app (complementPushforward D 𝒱)))).trans (Category.assoc _ _ _).symm).trans
    ((congrArg (· ≫ (TopCat.SheafCohomology.sheafPushforward (fibreToTube C x hx ≫ tubeProj C)).map
        ((sheafPullback (fibreToTube C x hx)).map (tubeMor C) ≫
          (tubeFibreMate C x hx).app (complementPushforward D 𝒱))) hc).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((TopCat.SheafCohomology.pullbackAdjunction (tubeProj C)).unit.app
            (complementPushforward C.DZ C.𝒱Z) ≫ ·)
          (((TopCat.SheafCohomology.sheafPushforward (tubeProj C)).map_comp
              ((TopCat.SheafCohomology.pullbackAdjunction (fibreToTube C x hx)).unit.app
                ((sheafPullback (tubeProj C)).obj (complementPushforward C.DZ C.𝒱Z)))
              ((TopCat.SheafCohomology.sheafPushforward (fibreToTube C x hx)).map
                ((sheafPullback (fibreToTube C x hx)).map (tubeMor C) ≫
                  (tubeFibreMate C x hx).app (complementPushforward D 𝒱)))).symm.trans
            ((congrArg (TopCat.SheafCohomology.sheafPushforward (tubeProj C)).map h1).trans
              ((TopCat.SheafCohomology.sheafPushforward (tubeProj C)).map_comp (tubeMor C)
                ((tubeToFibre C x hx).app (complementPushforward D 𝒱)))))).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (TopCat.SheafCohomology.sheafPushforward (tubeProj C)).map
                ((tubeToFibre C x hx).app (complementPushforward D 𝒱))) h2).trans
              (tubeNat_sheaf C x hx))))))

/-- **The derived restriction from the tube to the fibre, through the tube.** The inverse comparison for
`ρ ⋙ Γ(T, -)`, `R^q` of `tubeSectionsNat`, `R^q` of the tube restriction and the comparison for the fibre, is the
derived pullback along `s_x` followed by `R^qΓ` of the mate.
Source: `tubeSectionsNat_comp_tubeRestriction`; `TubePullbackDerived.rightDerivedCompObjHom_naturality_left`,
`TubePullbackDerived.rightDerivedCompObjHom_assoc`, `TubePullbackDerived.rightDerivedCompObjHom_naturality_right`,
`TubePullbackDerived.rightDerivedCompObjIso_hom_eq_hom`. -/
theorem tubePullback_restriction (q : ℕ) :
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (tubeRestrict C)
        (Stacks.Topology.sectionsFunctor (TopCat.of ↥(tube C)))
        (fun I _ ↦ rightAcyclic_tubeRestrict_of_injective C I) (complementPushforward D 𝒱)
        (Functor.rightAcyclic_of_exact _ _) q).inv ≫
      (NatTrans.rightDerived (tubeSectionsNat C) q).app (complementPushforward D 𝒱) ≫
      (NatTrans.rightDerived (ProperBaseChangeTube.tubeRestriction (TopCat.ofHom π) C.V x hx) q).app
        (complementPushforward D 𝒱) ≫
      TubePullbackDerived.rightDerivedCompObjHom
        (Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x))
        (Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x)))
        (complementPushforward D 𝒱)
        (Functor.rightAcyclic_of_exact
          (Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x))
          (complementPushforward D 𝒱)) q =
    TubePullbackDerived.derivedPullback (fibreToTube C x hx) ((tubeRestrict C).obj (complementPushforward D 𝒱)) q ≫
      ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))).rightDerived
        q).map ((tubeFibreMate C x hx).app (complementPushforward D 𝒱)) := by
  have h0 : (NatTrans.rightDerived (tubeSectionsNat C) q).app (complementPushforward D 𝒱) ≫
      (NatTrans.rightDerived (ProperBaseChangeTube.tubeRestriction (TopCat.ofHom π) C.V x hx) q).app
        (complementPushforward D 𝒱) =
      (NatTrans.rightDerived (Functor.whiskerLeft (tubeRestrict C)
        (TubePullbackDerived.sectionsPullbackNat (fibreToTube C x hx))) q).app (complementPushforward D 𝒱) ≫
      (NatTrans.rightDerived (F := tubeRestrict C ⋙ (sheafPullback (fibreToTube C x hx) ⋙
          Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))))
        (Functor.whiskerRight (tubeFibreMate C x hx)
          (Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x)))) q).app
        (complementPushforward D 𝒱) := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.rightDerived_comp, ← NatTrans.rightDerived_comp,
      tubeSectionsNat_comp_tubeRestriction]
  have hL : (NatTrans.rightDerived (F := tubeRestrict C ⋙ (sheafPullback (fibreToTube C x hx) ⋙
          Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))))
        (Functor.whiskerRight (tubeFibreMate C x hx)
          (Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x)))) q).app
        (complementPushforward D 𝒱) ≫
      TubePullbackDerived.rightDerivedCompObjHom
        (Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x))
        (Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x)))
        (complementPushforward D 𝒱)
        (Functor.rightAcyclic_of_exact
          (Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x))
          (complementPushforward D 𝒱)) q =
      TubePullbackDerived.rightDerivedCompObjHom (tubeRestrict C)
          (sheafPullback (fibreToTube C x hx) ⋙
            Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x)))
          (complementPushforward D 𝒱) (Functor.rightAcyclic_of_exact (tubeRestrict C) (complementPushforward D 𝒱)) q ≫
        TubePullbackDerived.rightDerivedCompObjHom (sheafPullback (fibreToTube C x hx))
          (Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x)))
          ((tubeRestrict C).obj (complementPushforward D 𝒱)) (Functor.rightAcyclic_of_exact _ _) q ≫
        ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))).rightDerived
          q).map ((tubeFibreMate C x hx).app (complementPushforward D 𝒱)) :=
    (TubePullbackDerived.rightDerivedCompObjHom_naturality_left (tubeFibreMate C x hx)
      (Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x)))
      (complementPushforward D 𝒱) (Functor.rightAcyclic_of_exact _ _) (Functor.rightAcyclic_of_exact _ _) q).trans
      ((congrArg (· ≫ ((Stacks.Topology.sectionsFunctor
          (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))).rightDerived q).map
            ((tubeFibreMate C x hx).app (complementPushforward D 𝒱)))
        (TubePullbackDerived.rightDerivedCompObjHom_assoc (tubeRestrict C) (sheafPullback (fibreToTube C x hx))
          (Stacks.Topology.sectionsFunctor (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x)))
          (complementPushforward D 𝒱) (Functor.rightAcyclic_of_exact _ _) (Functor.rightAcyclic_of_exact _ _)
          (Functor.rightAcyclic_of_exact _ _) q)).trans (Category.assoc _ _ _))
  have hR := TubePullbackDerived.rightDerivedCompObjHom_naturality_right (tubeRestrict C)
    (TubePullbackDerived.sectionsPullbackNat (fibreToTube C x hx)) (complementPushforward D 𝒱)
    (Functor.rightAcyclic_of_exact _ _) q
  have hinv : (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (tubeRestrict C)
        (Stacks.Topology.sectionsFunctor (TopCat.of ↥(tube C)))
        (fun I _ ↦ rightAcyclic_tubeRestrict_of_injective C I) (complementPushforward D 𝒱)
        (Functor.rightAcyclic_of_exact _ _) q).inv ≫
      TubePullbackDerived.rightDerivedCompObjHom (tubeRestrict C)
        (Stacks.Topology.sectionsFunctor (TopCat.of ↥(tube C))) (complementPushforward D 𝒱)
        (Functor.rightAcyclic_of_exact _ _) q = 𝟙 _ := by
    rw [← TubePullbackDerived.rightDerivedCompObjIso_hom_eq_hom (tubeRestrict C)
      (Stacks.Topology.sectionsFunctor (TopCat.of ↥(tube C)))
      (fun I _ ↦ rightAcyclic_tubeRestrict_of_injective C I)]
    exact Iso.inv_hom_id _
  rw [reassoc_of% h0, hL, reassoc_of% hR, reassoc_of% hinv]
  unfold TubePullbackDerived.derivedPullback
  rw [Category.assoc]

/-- **The tube pullback splits the fibre restriction at `x`.** `tubePullback C q` followed by the tube restriction to
the fibre over `x ∈ V` and the re-centred model identification is the identity.
Source: `tubePullback_restriction`, `tube_fiberMor`, `fiberMor_model_identity`;
`TubePullbackDerived.derivedPullback_naturality`, `TubePullbackDerived.derivedPullback_comp`. -/
theorem tubePullback_comp_tubeFibre [LocallyPathConnectedSpace S]
    (hcompact : IsCompact (ProperBaseChange.fiber (TopCat.ofHom π) x))
    (hsep : IsSeparatedMap ((TopCat.ofHom π).hom : X → S)) (q : ℕ) :
    tubePullback C q ≫
        ParabolicFibreDerived.tubeFibreRestrictionDerived (TopCat.ofHom π) C.V x hx hcompact hsep q
          (complementPushforward D 𝒱) ≫
        (ParabolicFibreDerived.ParabolicChartDerived.chartFiberDerivedModelIso C x hx q).hom =
      𝟙 _ := by
  have hmid := tubePullback_restriction C x hx q
  have hD : ((TopCat.SheafCohomology.pullbackCompIso (tubeProj C) (fibreToTube C x hx)).hom.app
        (complementPushforward C.DZ C.𝒱Z) ≫ (sheafPullback (fibreToTube C x hx)).map (tubeMor C)) ≫
        (tubeFibreMate C x hx).app (complementPushforward D 𝒱) =
      (C.recenter x hx).fiberMor :=
    (Category.assoc _ _ _).trans (tube_fiberMor C x hx)
  have hH := fiberMor_model_identity (C.recenter x hx) q
  unfold tubePullback ParabolicFibreDerived.tubeFibreRestrictionDerived
    ParabolicFibreDerived.ParabolicChartDerived.chartFiberDerivedModelIso
  rw [TubePullbackDerived.rightDerivedCompObjIso_hom_eq_hom]
  simp only [Category.assoc]
  rw [reassoc_of% hmid,
    reassoc_of% (TubePullbackDerived.derivedPullback_naturality (fibreToTube C x hx) (tubeMor C) q),
    reassoc_of% (TubePullbackDerived.derivedPullback_comp (tubeProj C) (fibreToTube C x hx)
      (complementPushforward C.DZ C.𝒱Z) q),
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hD]
  exact hH

end Fibre

end Tube

section Family

variable [LocallyPathConnectedSpace S]

/-- **The tube pullback section**: over the chart at `a`, `tubePullback` splits every
fibre restriction `tubeFibreDerived P a x hx`, `x ∈ V_a`.
Source: `tubePullback_comp_tubeFibre`; `TubeFibreClasses.TubePullbackSection` (definition). -/
theorem tubePullbackSection (P : ParabolicFamily S) (a : S) : TubeFibreClasses.TubePullbackSection P a := by
  unfold TubeFibreClasses.TubePullbackSection
  exact ⟨tubePullback (P.chart a) 1, fun x hx ↦ tubePullback_comp_tubeFibre (P.chart a) x hx
    (P.isProperMap.isCompact_preimage isCompact_singleton) P.isSeparatedMap 1⟩

/-- **The tube classes of every parabolic family** (unit F-PBC-2).
Source: `tubePullbackSection`; `TubeFibreClasses.tubeFibreClasses_of_tubePullbackSection`. -/
theorem tubeFibreClasses (P : ParabolicFamily S) : ParabolicFibreDerived.TubeFibreClasses P :=
  TubeFibreClasses.tubeFibreClasses_of_tubePullbackSection P (tubePullbackSection P)

/-- **Unit F-PBC-3 for every parabolic family**: `LocallyConstantOnChartsDerived` for every rational form.
Source: `tubePullbackSection`; `TubeFibreClasses.locallyConstantOnChartsDerived_of_tubePullbackSection`. -/
theorem locallyConstantOnChartsDerived (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) :
    ParabolicFibreDerived.LocallyConstantOnChartsDerived P H :=
  TubeFibreClasses.locallyConstantOnChartsDerived_of_tubePullbackSection P H (tubePullbackSection P)

end Family

end HodgeLean.Foundations.Library.SheafLocalSystem.TubePullback
