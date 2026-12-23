module

public import HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomologyDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.HomeomorphCohomology
public import HodgeLean.Foundations.Library.SheafLocalSystem.FlatSectionPaths
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Functors.Pullback.UnitOnSections

@[expose] public section

/-!
# Functoriality of `sheafH1Comap` and the open-embedding comparison (foundations F-D, F-E of unit C10)

PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473 ("The description of the monodromy is
[DW1, Lemma 2.2 and Theorem 2.5]"), read through DW1 §1.3, proof of Lemma 1.2.
Iversen, *Cohomology of Sheaves* (1986), ch. II, §4-§5 (inverse images and their cohomology; citation not checked
against the text).

Two foundations that the range half of `ParabolicProofs.sheafH1_pushforward_restrict_injective_range_aux` needs:

* F-D `sheafH1Comap_eq_zero_iff_cohomologyPullback_eq_zero`: for an open embedding `f : B' → B`, the comparison
  `f⁻¹(L.toAbSheaf) ⟶ (f^*L).toAbSheaf` is an isomorphism (`isIso_comapAdj`, checked on stalks with the germ
  computation of the ported Stacks layer), so `sheafH1Comap f c` vanishes iff F1's `cohomologyPullback f c` does;
* F-E `sheafH1Comap_comp_eq_zero_iff`: `sheafH1Comap` is functorial in the map, up to the identification
  `(L.pullback (g.comp h)).toAbSheaf ≅ ((L.pullback g).pullback h).toAbSheaf` (`pullbackCompIsoToAbSheaf`, the
  identity on sections), which is invisible in vanishing form.

General sheaf theory, no family or paper object.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.SheafCohomology HodgeLean.Foundations.Program
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open HodgeLean.Foundations.Library.SheafLocalSystem.FlatSectionPaths
open HodgeLean.Foundations.Library.SheafLocalSystem.HomeomorphCohomology

namespace HodgeLean.Foundations.Library.SheafLocalSystem

namespace SheafH1ComapFunctorial

variable {B B' B'' : Type} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']

/-- The comparison `f⁻¹(L.toAbSheaf) ⟶ (f^*L).toAbSheaf`, adjoint to pulling back flat sections; the second
factor of `sheafH1Comap`.
Source: `d1_LocalSystem.sheafH1Comap` (definition); Iversen, *Cohomology of Sheaves* (1986), ch. II, §4
(citation not checked against the text). -/
def comapAdj (L : d1_LocalSystem B) (f : C(B', B)) :
    (sheafPullback (TopCat.ofHom f)).obj L.toAbSheaf ⟶ (L.pullback f).toAbSheaf :=
  ((pullbackAdjunction (TopCat.ofHom f)).homEquiv _ _).symm (L.toAbSheafComapHom f)

/-- `sheafH1Comap` is F1's pullback followed by `comapAdj`.
Source: `d1_LocalSystem.sheafH1Comap` (definition). -/
theorem sheafH1Comap_apply (L : d1_LocalSystem B) (f : C(B', B)) (c : Sheaf.H.{0} L.toAbSheaf 1) :
    L.sheafH1Comap f c =
      Sheaf.H.map (comapAdj L f) 1 (cohomologyPullback (TopCat.ofHom f) L.toAbSheaf 1 c) := rfl

/-- The unit of the inverse-image adjunction followed by `comapAdj` is pulling back flat sections.
Source: Mathlib `CategoryTheory.Adjunction.homEquiv_unit`. -/
theorem unit_comp_comapAdj (L : d1_LocalSystem B) (f : C(B', B)) :
    (pullbackAdjunction (TopCat.ofHom f)).unit.app L.toAbSheaf ≫
        (sheafPushforward (TopCat.ofHom f)).map (comapAdj L f) = L.toAbSheafComapHom f :=
  ((pullbackAdjunction (TopCat.ofHom f)).homEquiv _ _).apply_symm_apply (L.toAbSheafComapHom f)

/-! ### F-E: functoriality -/

/-- The identity on sections `(L.pullback (g.comp h)).toAbSheaf ⟶ ((L.pullback g).pullback h).toAbSheaf`: the
two local systems have the same fibres and the same transport along paths.
Source: `d1_LocalSystem.pullback_transport`; Mathlib `ObjectProperty.homMk`. -/
def pullbackCompHom (L : d1_LocalSystem B) (g : C(B', B)) (h : C(B'', B')) :
    (L.pullback (g.comp h)).toAbSheaf ⟶ ((L.pullback g).pullback h).toAbSheaf :=
  ObjectProperty.homMk
    { app := fun _ ↦ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).map (ModuleCat.ofHom
        { toFun := fun s ↦ ⟨s.1, s.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl })
      naturality := fun _ _ _ ↦ rfl }

/-- The inverse of `pullbackCompHom`, again the identity on sections.
Source: `d1_LocalSystem.pullback_transport`; Mathlib `ObjectProperty.homMk`. -/
def pullbackCompInv (L : d1_LocalSystem B) (g : C(B', B)) (h : C(B'', B')) :
    ((L.pullback g).pullback h).toAbSheaf ⟶ (L.pullback (g.comp h)).toAbSheaf :=
  ObjectProperty.homMk
    { app := fun _ ↦ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).map (ModuleCat.ofHom
        { toFun := fun s ↦ ⟨s.1, s.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl })
      naturality := fun _ _ _ ↦ rfl }

/-- `(L.pullback (g.comp h)).toAbSheaf ≅ ((L.pullback g).pullback h).toAbSheaf`, the identity on sections.
Source: `pullbackCompHom`, `pullbackCompInv`. -/
def pullbackCompIsoToAbSheaf (L : d1_LocalSystem B) (g : C(B', B)) (h : C(B'', B')) :
    (L.pullback (g.comp h)).toAbSheaf ≅ ((L.pullback g).pullback h).toAbSheaf where
  hom := pullbackCompHom L g h
  inv := pullbackCompInv L g h
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The two comparisons out of `h⁻¹ g⁻¹ L` agree: the one through `(g.comp h)⁻¹ L` and the one through
`h⁻¹ (g^*L)`. Both transpose, along the two adjunctions, to pulling back flat sections along `g.comp h`.
Source: F1 `TopCat.SheafCohomology.pullbackCompIso_unit`; Mathlib
`CategoryTheory.Adjunction.homEquiv_naturality_left`, `CategoryTheory.Adjunction.homEquiv_naturality_right`. -/
theorem comapAdj_comp (L : d1_LocalSystem B) (g : C(B', B)) (h : C(B'', B')) :
    (pullbackCompIso (TopCat.ofHom g) (TopCat.ofHom h)).inv.app L.toAbSheaf ≫
        comapAdj L (g.comp h) ≫ pullbackCompHom L g h =
      (sheafPullback (TopCat.ofHom h)).map (comapAdj L g) ≫ comapAdj (L.pullback g) h := by
  apply ((pullbackAdjunction (TopCat.ofHom h)).homEquiv _ _).injective
  apply ((pullbackAdjunction (TopCat.ofHom g)).homEquiv _ _).injective
  have hR : ((pullbackAdjunction (TopCat.ofHom h)).homEquiv _ _)
      ((sheafPullback (TopCat.ofHom h)).map (comapAdj L g) ≫ comapAdj (L.pullback g) h) =
      comapAdj L g ≫ (L.pullback g).toAbSheafComapHom h := by
    rw [Adjunction.homEquiv_naturality_left]
    exact congrArg (comapAdj L g ≫ ·) (Equiv.apply_symm_apply _ _)
  have hR2 : ((pullbackAdjunction (TopCat.ofHom g)).homEquiv _ _)
      (comapAdj L g ≫ (L.pullback g).toAbSheafComapHom h) =
      L.toAbSheafComapHom g ≫
        (sheafPushforward (TopCat.ofHom g)).map ((L.pullback g).toAbSheafComapHom h) := by
    rw [Adjunction.homEquiv_naturality_right]
    exact congrArg (· ≫ (sheafPushforward (TopCat.ofHom g)).map ((L.pullback g).toAbSheafComapHom h))
      (Equiv.apply_symm_apply _ _)
  rw [hR, hR2, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hu : (pullbackAdjunction (TopCat.ofHom (g.comp h))).unit.app L.toAbSheaf ≫
      (sheafPushforward (TopCat.ofHom (g.comp h))).map
        ((pullbackCompIso (TopCat.ofHom g) (TopCat.ofHom h)).hom.app L.toAbSheaf) =
      (pullbackAdjunction (TopCat.ofHom g)).unit.app L.toAbSheaf ≫
        (sheafPushforward (TopCat.ofHom g)).map ((pullbackAdjunction (TopCat.ofHom h)).unit.app
          ((sheafPullback (TopCat.ofHom g)).obj L.toAbSheaf)) :=
    pullbackCompIso_unit (TopCat.ofHom g) (TopCat.ofHom h) L.toAbSheaf
  have hU : (pullbackAdjunction (TopCat.ofHom (g.comp h))).unit.app L.toAbSheaf ≫
      (sheafPushforward (TopCat.ofHom (g.comp h))).map (comapAdj L (g.comp h)) =
      L.toAbSheafComapHom (g.comp h) := unit_comp_comapAdj L (g.comp h)
  have hT : L.toAbSheafComapHom (g.comp h) ≫
        (sheafPushforward (TopCat.ofHom (g.comp h))).map (pullbackCompHom L g h) =
      L.toAbSheafComapHom g ≫
        (sheafPushforward (TopCat.ofHom g)).map ((L.pullback g).toAbSheafComapHom h) := rfl
  have hI : (sheafPushforward (TopCat.ofHom (g.comp h))).map
        (comapAdj L (g.comp h) ≫ pullbackCompHom L g h) =
      (sheafPushforward (TopCat.ofHom (g.comp h))).map
          ((pullbackCompIso (TopCat.ofHom g) (TopCat.ofHom h)).hom.app L.toAbSheaf) ≫
        (sheafPushforward (TopCat.ofHom (g.comp h))).map
          ((pullbackCompIso (TopCat.ofHom g) (TopCat.ofHom h)).inv.app L.toAbSheaf ≫
              comapAdj L (g.comp h) ≫ pullbackCompHom L g h) := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app_assoc]
  have hchain : L.toAbSheafComapHom (g.comp h) ≫
        (sheafPushforward (TopCat.ofHom (g.comp h))).map (pullbackCompHom L g h) =
      ((pullbackAdjunction (TopCat.ofHom g)).unit.app L.toAbSheaf ≫
        (sheafPushforward (TopCat.ofHom g)).map ((pullbackAdjunction (TopCat.ofHom h)).unit.app
          ((sheafPullback (TopCat.ofHom g)).obj L.toAbSheaf))) ≫
        (sheafPushforward (TopCat.ofHom (g.comp h))).map
          ((pullbackCompIso (TopCat.ofHom g) (TopCat.ofHom h)).inv.app L.toAbSheaf ≫
              comapAdj L (g.comp h) ≫ pullbackCompHom L g h) := by
    rw [← hU, Category.assoc, ← Functor.map_comp, hI, ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ (sheafPushforward (TopCat.ofHom (g.comp h))).map
      ((pullbackCompIso (TopCat.ofHom g) (TopCat.ofHom h)).inv.app L.toAbSheaf ≫
              comapAdj L (g.comp h) ≫ pullbackCompHom L g h)) hu
  refine Eq.trans ?_ (hchain.symm.trans hT)
  refine (congrArg (fun k ↦ (pullbackAdjunction (TopCat.ofHom g)).unit.app L.toAbSheaf ≫ k)
    ((sheafPushforward (TopCat.ofHom g)).map_comp _ _)).trans ?_
  exact (Category.assoc _ _ _).symm

/-- **Functoriality of `sheafH1Comap`**, up to the identity-on-sections isomorphism
`pullbackCompIsoToAbSheaf`.
Source: F1 `TopCat.SheafCohomology.cohomologyPullback_comp`, `TopCat.SheafCohomology.cohomologyPullback_map`
(The Stacks Project, Tag 01FF); `comapAdj_comp`. -/
theorem sheafH1Comap_comp_apply (L : d1_LocalSystem B) (g : C(B', B)) (h : C(B'', B'))
    (c : Sheaf.H.{0} L.toAbSheaf 1) :
    Sheaf.H.map (pullbackCompHom L g h) 1 (L.sheafH1Comap (g.comp h) c) =
      (L.pullback g).sheafH1Comap h (L.sheafH1Comap g c) := by
  have hcomp : cohomologyPullback (TopCat.ofHom (g.comp h)) L.toAbSheaf 1 c =
      Sheaf.H.map ((pullbackCompIso (TopCat.ofHom g) (TopCat.ofHom h)).inv.app L.toAbSheaf) 1
        (cohomologyPullback (TopCat.ofHom h) _ 1 (cohomologyPullback (TopCat.ofHom g) L.toAbSheaf 1 c)) :=
    cohomologyPullback_comp (TopCat.ofHom g) (TopCat.ofHom h) L.toAbSheaf 1 c
  calc Sheaf.H.map (pullbackCompHom L g h) 1 (L.sheafH1Comap (g.comp h) c)
      = Sheaf.H.map (pullbackCompHom L g h) 1 (Sheaf.H.map (comapAdj L (g.comp h)) 1
          (Sheaf.H.map ((pullbackCompIso (TopCat.ofHom g) (TopCat.ofHom h)).inv.app L.toAbSheaf) 1
            (cohomologyPullback (TopCat.ofHom h) _ 1
              (cohomologyPullback (TopCat.ofHom g) L.toAbSheaf 1 c)))) :=
        congrArg (fun y ↦ Sheaf.H.map (pullbackCompHom L g h) 1
          (Sheaf.H.map (comapAdj L (g.comp h)) 1 y)) hcomp
    _ = Sheaf.H.map ((pullbackCompIso (TopCat.ofHom g) (TopCat.ofHom h)).inv.app L.toAbSheaf ≫
          comapAdj L (g.comp h) ≫ pullbackCompHom L g h) 1
            (cohomologyPullback (TopCat.ofHom h) _ 1
              (cohomologyPullback (TopCat.ofHom g) L.toAbSheaf 1 c)) := by
        rw [Sheaf.H.map_comp_apply, Sheaf.H.map_comp_apply]
    _ = Sheaf.H.map ((sheafPullback (TopCat.ofHom h)).map (comapAdj L g) ≫
          comapAdj (L.pullback g) h) 1
            (cohomologyPullback (TopCat.ofHom h) _ 1
              (cohomologyPullback (TopCat.ofHom g) L.toAbSheaf 1 c)) := by
        rw [comapAdj_comp]
    _ = Sheaf.H.map (comapAdj (L.pullback g) h) 1 (cohomologyPullback (TopCat.ofHom h) _ 1
          (Sheaf.H.map (comapAdj L g) 1 (cohomologyPullback (TopCat.ofHom g) L.toAbSheaf 1 c))) := by
        rw [Sheaf.H.map_comp_apply, cohomologyPullback_map]
    _ = (L.pullback g).sheafH1Comap h (L.sheafH1Comap g c) := rfl

/-! ### F-D: the comparison along an open embedding -/

/-- On sections over `U`, the unit of the inverse-image adjunction followed by `comapAdj` pulls back flat sections.
Source: `unit_comp_comapAdj`. -/
theorem comapAdj_app_unit (L : d1_LocalSystem B) (f : C(B', B)) (U : Opens (TopCat.of B))
    (s : ToType (L.toAbSheaf.obj.obj (op U))) :
    (comapAdj L f).hom.app (op ((Opens.map (TopCat.ofHom f)).obj U))
        (((pullbackAdjunction (TopCat.ofHom f)).unit.app L.toAbSheaf).hom.app (op U) s) =
      (L.toAbSheafComapHom f).hom.app (op U) s :=
  congrArg (fun m ↦ m.hom.app (op U) s) (unit_comp_comapAdj L f)

/-- The stalk map of `comapAdj` at `x` sends the germ of a section `s` of `L` at `f x` (read in `f⁻¹ L` through the
stalk comparison) to the germ at `x` of the pulled-back flat section.
Source: ported Stacks `Stacks.Topology.germ_unit_app` (The Stacks Project, Tag 008H); Mathlib
`TopCat.Presheaf.stalkFunctor_map_germ_apply`; `comapAdj_app_unit`. -/
theorem stalk_comapAdj_germ (L : d1_LocalSystem B) (f : C(B', B)) (U : Opens (TopCat.of B))
    (x : TopCat.of B')
    (hx : f x ∈ U) (s : ToType (L.toAbSheaf.obj.obj (op U))) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (comapAdj L f).hom
        (Stacks.Topology.ambientStalkHom (TopCat.ofHom f) L.toAbSheaf x
          (TopCat.Presheaf.germ L.toAbSheaf.obj U (f x) hx s)) =
      TopCat.Presheaf.germ (L.pullback f).toAbSheaf.obj ((Opens.map (TopCat.ofHom f)).obj U) x hx
        ((L.toAbSheafComapHom f).hom.app (op U) s) := by
  have h1 := Stacks.Topology.germ_unit_app (TopCat.ofHom f) L.toAbSheaf U x hx s
  refine (congrArg (fun t ↦ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (comapAdj L f).hom t)
    h1.symm).trans ?_
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply _ x hx (comapAdj L f).hom _).trans ?_
  exact congrArg _ (comapAdj_app_unit L f U s)

/-- The image `f(U')` of an open set under an open embedding, as an open set.
Source: Mathlib `Topology.IsOpenEmbedding.isOpenMap`. -/
def imageOpen {f : C(B', B)} (hf : Topology.IsOpenEmbedding f) (U' : Opens B') : Opens B :=
  ⟨f '' U', hf.isOpenMap _ U'.isOpen⟩

/-- Membership in `imageOpen`.
Source: Mathlib `Set.mem_image`. -/
theorem mem_imageOpen {f : C(B', B)} (hf : Topology.IsOpenEmbedding f) (U' : Opens B') (y : B) :
    y ∈ imageOpen hf U' ↔ ∃ x, x ∈ U' ∧ f x = y := Iff.rfl

/-- A path in `B` between points of the image of an embedding, staying in the image, lifts to `B'`.
Source: Mathlib `Topology.IsEmbedding.continuous_iff`. -/
theorem exists_lift_path {f : C(B', B)} (hf : Topology.IsOpenEmbedding f) {a b : B'} (γ : Path (f a) (f b))
    (hγ : ∀ τ, γ τ ∈ Set.range f) : ∃ γ' : Path a b, ∀ τ, f (γ' τ) = γ τ := by
  choose k hk using hγ
  have hkc : Continuous k := hf.isEmbedding.continuous_iff.2 (by
    have : (⇑f ∘ k) = ⇑γ := funext hk
    rw [this]
    exact γ.continuous)
  exact ⟨⟨⟨k, hkc⟩, hf.injective ((hk 0).trans γ.source), hf.injective ((hk 1).trans γ.target)⟩, hk⟩

/-- Extension of a section of `f^*L` over `U'` to a section of `L` over `f(U')`, for an open embedding `f`: the value
at `y = f x` is the value at `x`, moved along the equality `f x = y`.
Source: `FlatSectionPaths.constPath`. -/
def extendFun (L : d1_LocalSystem B) {f : C(B', B)} (hf : Topology.IsOpenEmbedding f) (U' : Opens B')
    (t : ∀ x : U', (L.pullback f).fiber x) : ∀ y : imageOpen hf U', L.fiber y :=
  fun y ↦ L.transport
    (Path.Homotopic.Quotient.mk (constPath ((mem_imageOpen hf U' y.1).1 y.2).choose_spec.2))
    (t ⟨((mem_imageOpen hf U' y.1).1 y.2).choose, ((mem_imageOpen hf U' y.1).1 y.2).choose_spec.1⟩)

/-- `extendFun` at `f x` is the value at `x`.
Source: `FlatSectionPaths.transport_eq_of_eq`, `d1_LocalSystem.d1per_transport_refl`. -/
theorem extendFun_apply (L : d1_LocalSystem B) {f : C(B', B)} (hf : Topology.IsOpenEmbedding f)
    (U' : Opens B') (t : ∀ x : U', (L.pullback f).fiber x) (x : B') (hx : x ∈ U')
    (hy : f x ∈ imageOpen hf U') : extendFun L hf U' t ⟨f x, hy⟩ = t ⟨x, hx⟩ := by
  have hy' := (mem_imageOpen hf U' (f x)).1 hy
  have hpt : (⟨hy'.choose, hy'.choose_spec.1⟩ : U') = ⟨x, hx⟩ :=
    Subtype.ext (hf.injective hy'.choose_spec.2)
  have key := transport_eq_of_eq (L := L) (fun p : U' ↦ f p.1) t hpt (constPath hy'.choose_spec.2)
    (Path.refl (f x)) (constPath_apply _) (fun _ ↦ rfl)
  exact key.trans (L.d1per_transport_refl _ _)

/-- `extendFun` of a flat section is flat.
Source: `exists_lift_path`, `extendFun_apply`, `FlatSectionPaths.transport_congr_path`,
`d1_LocalSystem.pullback_transport`. -/
theorem isFlatSection_extendFun (L : d1_LocalSystem B) {f : C(B', B)} (hf : Topology.IsOpenEmbedding f)
    (U' : Opens B') (t : ∀ x : U', (L.pullback f).fiber x) (ht : (L.pullback f).IsFlatSection U' t) :
    L.IsFlatSection (imageOpen hf U') (extendFun L hf U' t) := by
  rintro ⟨y, x, hxU', rfl⟩
  obtain ⟨W', hW'U', hxW', hflat⟩ := ht ⟨x, hxU'⟩
  refine ⟨imageOpen hf W', Set.image_mono hW'U', ⟨x, hxW', rfl⟩, ?_⟩
  rintro _ _ ⟨a, haW', rfl⟩ ⟨b, hbW', rfl⟩ γ hγ
  obtain ⟨γ', hγ'⟩ := exists_lift_path hf γ (fun τ ↦ Set.image_subset_range _ _ (hγ τ))
  have hγ'W : ∀ τ, γ' τ ∈ W' := fun τ ↦ by
    obtain ⟨c, hc, hfc⟩ := hγ τ
    rw [← hγ' τ] at hfc
    exact hf.injective hfc ▸ hc
  refine (congrArg (fun v ↦ L.transport (Path.Homotopic.Quotient.mk γ) v)
    (extendFun_apply L hf U' t a (hW'U' haW') _)).trans ?_
  refine Eq.trans ?_ (extendFun_apply L hf U' t b (hW'U' hbW') _).symm
  refine (congrArg (fun T ↦ T (t ⟨a, hW'U' haW'⟩))
    (transport_congr_path L γ (γ'.map f.continuous) (fun τ ↦ (hγ' τ).symm))).trans ?_
  exact hflat a b haW' hbW' γ' hγ'W

/-- The section of `L` over `f(U')` extending a flat section of `f^*L` over `U'`.
Source: `extendFun`, `isFlatSection_extendFun`. -/
def extendSection (L : d1_LocalSystem B) {f : C(B', B)} (hf : Topology.IsOpenEmbedding f) (U' : Opens B')
    (t : ToType ((L.pullback f).toAbSheaf.obj.obj (op U'))) :
    ToType (L.toAbSheaf.obj.obj (op (imageOpen hf U'))) :=
  (⟨extendFun L hf U' (t : (L.pullback f).flatSections U').1,
    isFlatSection_extendFun L hf U' _ (t : (L.pullback f).flatSections U').2⟩ :
      L.flatSections (imageOpen hf U'))

/-- The stalk map of `comapAdj` along an open embedding is bijective.
Source: ported Stacks `Stacks.Topology.exists_ambientSection_germ`, `Stacks.Topology.isIso_ambientStalkHom` (The
Stacks Project, Tag 008H); Mathlib `TopCat.Presheaf.germ_eq`, `TopCat.Presheaf.exists_germ_eq`;
`stalk_comapAdj_germ`, `extendSection`. -/
theorem stalk_comapAdj_bijective (L : d1_LocalSystem B) {f : C(B', B)} (hf : Topology.IsOpenEmbedding f)
    (x : TopCat.of B') :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (comapAdj L f).hom) := by
  constructor
  · refine (injective_iff_map_eq_zero
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (comapAdj L f).hom).hom).2 fun a ha ↦ ?_
    obtain ⟨U, hU, s, rfl⟩ := Stacks.Topology.exists_ambientSection_germ (TopCat.ofHom f) L.toAbSheaf x a
    have h2 := (stalk_comapAdj_germ L f U x hU s).symm.trans ha
    have h3 : TopCat.Presheaf.germ (L.pullback f).toAbSheaf.obj ((Opens.map (TopCat.ofHom f)).obj U) x hU
        ((L.toAbSheafComapHom f).hom.app (op U) s) =
        TopCat.Presheaf.germ (L.pullback f).toAbSheaf.obj ((Opens.map (TopCat.ofHom f)).obj U) x hU 0 :=
      h2.trans (map_zero _).symm
    obtain ⟨W', hxW', iU, iV, heq⟩ := TopCat.Presheaf.germ_eq _ x hU hU _ _ h3
    rw [map_zero] at heq
    have hzero : ∀ w : W', (s : L.flatSections U).1 ⟨f w, iU.le w.2⟩ = 0 := fun w ↦
      congrArg (fun u : (L.pullback f).flatSections W' ↦ u.1 w) heq
    let V : Opens (TopCat.of B) := imageOpen hf W' ⊓ U
    have hxV : f x ∈ V := ⟨⟨x, hxW', rfl⟩, hU⟩
    have hres : L.toAbSheaf.obj.map (homOfLE (inf_le_right : V ≤ U)).op s = 0 := by
      apply Subtype.ext
      funext y
      obtain ⟨y, hy⟩ := y
      obtain ⟨⟨w, hw, rfl⟩, -⟩ := hy
      exact hzero ⟨w, hw⟩
    have hgerm : TopCat.Presheaf.germ L.toAbSheaf.obj U (f x) hU s = 0 :=
      (TopCat.Presheaf.germ_res_apply L.toAbSheaf.obj (homOfLE (inf_le_right : V ≤ U)) (f x) hxV
        s).symm.trans ((congrArg (fun u ↦ TopCat.Presheaf.germ L.toAbSheaf.obj V (f x) hxV u)
          hres).trans (map_zero _))
    exact (congrArg (fun u ↦ Stacks.Topology.ambientStalkHom (TopCat.ofHom f) L.toAbSheaf x u)
      hgerm).trans (map_zero _)
  · intro b
    obtain ⟨U', hxU', t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (L.pullback f).toAbSheaf.obj b
    have hy : f x ∈ imageOpen hf U' := ⟨x, hxU', rfl⟩
    refine ⟨Stacks.Topology.ambientStalkHom (TopCat.ofHom f) L.toAbSheaf x
      (TopCat.Presheaf.germ L.toAbSheaf.obj (imageOpen hf U') (f x) hy (extendSection L hf U' t)), ?_⟩
    refine (stalk_comapAdj_germ L f (imageOpen hf U') x hy _).trans ?_
    have hle : U' ≤ (Opens.map (TopCat.ofHom f)).obj (imageOpen hf U') := fun z hz ↦ ⟨z, hz, rfl⟩
    have hres : (L.pullback f).toAbSheaf.obj.map (homOfLE hle).op
        ((L.toAbSheafComapHom f).hom.app (op (imageOpen hf U')) (extendSection L hf U' t)) = t := by
      apply Subtype.ext
      funext z
      exact extendFun_apply L hf U' (t : (L.pullback f).flatSections U').1 z.1 z.2 _
    exact (TopCat.Presheaf.germ_res_apply (L.pullback f).toAbSheaf.obj (homOfLE hle) x hxU'
      _).symm.trans (congrArg (fun u ↦ TopCat.Presheaf.germ (L.pullback f).toAbSheaf.obj U' x hxU' u) hres)

/-- **Along an open embedding, the comparison `f⁻¹(L.toAbSheaf) ⟶ (f^*L).toAbSheaf` is an isomorphism.**
Source: `stalk_comapAdj_bijective`; Mathlib `TopCat.Presheaf.isIso_of_stalkFunctor_map_iso`. -/
theorem isIso_comapAdj (L : d1_LocalSystem B) {f : C(B', B)} (hf : Topology.IsOpenEmbedding f) :
    IsIso (comapAdj L f) := by
  have : ∀ x : TopCat.of B', IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (comapAdj L f).hom) :=
    fun x ↦ (ConcreteCategory.isIso_iff_bijective _).2 (stalk_comapAdj_bijective L hf x)
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
    (F := ((sheafPullback (TopCat.ofHom f)).obj L.toAbSheaf : TopCat.Sheaf AddCommGrpCat.{0} _))
    (comapAdj L f)

end SheafH1ComapFunctorial

/-- **F-D: the comparison `f⁻¹ L ≅ f^*L` along an open embedding, in vanishing form.** For an open embedding
`f : B' → B` and a class `c ∈ H¹(B, L)`, the local-system pullback `sheafH1Comap f c ∈ H¹(B', f^*L)` vanishes iff
F1's sheaf pullback `cohomologyPullback f c ∈ H¹(B', f⁻¹ L)` does. Source: Iversen, *Cohomology of Sheaves* (1986),
ch. II, §4 (the inverse image of a locally constant sheaf along an open embedding is its restriction; citation not
checked against the text); The Stacks Project, Tag 008H (stalks of an inverse image). PAPER: lem:gm
(weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473, through DW1 §1.3, proof of Lemma 1.2 (arXiv:math/0310139v2, p.
5: the restriction `H¹(U, 𝒱) → H¹(U_i^*, 𝒱|_{U_i^*})`). -/
theorem sheafH1Comap_eq_zero_iff_cohomologyPullback_eq_zero {B B' : Type} [TopologicalSpace B]
    [TopologicalSpace B'] (L : d1_LocalSystem B) (f : C(B', B)) (hf : Topology.IsOpenEmbedding f)
    (c : Sheaf.H.{0} L.toAbSheaf 1) :
    L.sheafH1Comap f c = 0 ↔ cohomologyPullback (TopCat.ofHom f) L.toAbSheaf 1 c = 0 := by
  have := SheafH1ComapFunctorial.isIso_comapAdj L hf
  rw [SheafH1ComapFunctorial.sheafH1Comap_apply]
  exact (injective_iff_map_eq_zero' _).1
    (H_map_bijective_of_iso (asIso (SheafH1ComapFunctorial.comapAdj L f)) 1).1 _

/-- **F-E: functoriality of `sheafH1Comap`, in vanishing form.** For continuous maps `g : B' → B` and
`h : B'' → B'` and a class `c ∈ H¹(B, L)`, the pullback of `c` along `g ∘ h` vanishes iff the pullback along `h` of
its pullback along `g` does. Source: Iversen, *Cohomology of Sheaves* (1986), ch. II, §5 (functoriality of the
inverse image on cohomology; citation not checked against the text); F1
`TopCat.SheafCohomology.cohomologyPullback_comp` (The Stacks Project, Tag 01FF). PAPER: lem:gm
(weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473, through DW1 §1.3, proof of Lemma 1.2 (arXiv:math/0310139v2, p.
5: restriction to smaller discs). -/
theorem sheafH1Comap_comp_eq_zero_iff {B B' B'' : Type} [TopologicalSpace B]
    [TopologicalSpace B'] [TopologicalSpace B''] (L : d1_LocalSystem B) (g : C(B', B))
    (h : C(B'', B')) (c : Sheaf.H.{0} L.toAbSheaf 1) :
    L.sheafH1Comap (g.comp h) c = 0 ↔ (L.pullback g).sheafH1Comap h (L.sheafH1Comap g c) = 0 := by
  rw [← SheafH1ComapFunctorial.sheafH1Comap_comp_apply L g h c]
  exact ((injective_iff_map_eq_zero' _).1
    (H_map_bijective_of_iso (SheafH1ComapFunctorial.pullbackCompIsoToAbSheaf L g h) 1).1 _).symm

end HodgeLean.Foundations.Library.SheafLocalSystem
