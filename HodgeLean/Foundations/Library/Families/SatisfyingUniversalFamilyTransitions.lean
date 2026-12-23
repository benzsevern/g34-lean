module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyDefs
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilySteps
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_eq_of_isPullback_of_isPullback_of_three_le_of_locally
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback_univ
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_LocIsoOnBase_equivalence
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_LocIsoOnBase_pullback_of_comp_eq
public import Mathlib.AlgebraicGeometry.RelativeGluing

@[expose] public section

/-! # The relative gluing datum of a fine moduli scheme of `Satisfying` objects

H-mod unit A2u-2P round 2. Over every affine open `U` of a fine moduli scheme `M` choose an object
`piece hM U` over `Γ(M, U)` classified by `Spec Γ(M, U) ⟶ M`. For `U ≤ V` the base change of
`piece hM V` along the restriction (FLT `PolarisedAbelianScheme.exists_isPullback_univ`) is
isomorphic to `piece hM U` (fine moduli), which gives a base-change morphism
`transition : (piece hM U).A ⟶ (piece hM V).A` (`IsLocalPullbackHom`). Such morphisms are unique
(FLT rigidity, `PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally`), so
the transitions are functorial, and they form a Mathlib relative gluing datum (`gluingData`, Stacks
Tag 01LH) on the directed cover of `M` by its affine opens.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- A global isomorphism of modules is an isomorphism locally on the base. Source: FLT port of
anthropics/fermats-last-theorem at 6e837e75, `Polarisation.LocIsoOnBase` (definition, checked
against source). Source: Hartshorne, *Algebraic Geometry* (1977), Prop. II.1.1 (citation not checked
against the text). -/
theorem locIsoOnBase_of_iso {S : Type} [CommRing S] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of S)) {N N' : X.Modules} (e : N ≅ N') :
    Polarisation.LocIsoOnBase f N N' :=
  fun _ ↦ ⟨⊤, by simp, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

/-- The product of a relative group law only depends on the underlying morphisms of its arguments.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `RelativeGroupLaw` (definition,
checked against source). -/
theorem mul_val_congr {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : GoodReductionJacobian.RelativeGroupLaw S f) {T : Scheme.{0}}
    {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (ht : t₁ = t₂) (x₁ y₁ : SchemeHomOver t₁ f)
    (x₂ y₂ : SchemeHomOver t₂ f) (hx : x₁.1 = x₂.1) (hy : y₁.1 = y₂.1) :
    (L.mul t₁ x₁ y₁).1 = (L.mul t₂ x₂ y₂).1 := by
  subst ht
  rw [Subtype.ext hx, Subtype.ext hy]

/-- Transport of `IsLocalPullbackHom` along an equality of base morphisms.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `PolarisedAbelianScheme.IsPullback`
(checked against source). -/
theorem IsLocalPullbackHom.congr_base {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S']
    {σ σ' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)}
    {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'} {c : u'.A ⟶ u.A}
    (hσ : σ = σ') (h : IsLocalPullbackHom σ u u' c) : IsLocalPullbackHom σ' u u' c :=
  hσ ▸ h

/-- The identity is a base-change morphism along the identity of the base.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.IsPullback.congr_and_id` (checked against source). -/
theorem isLocalPullbackHom_id {g d n : ℕ} {S : Type} [CommRing S]
    (u : PolarisedAbelianScheme g d n S) : IsLocalPullbackHom (𝟙 _) u u (𝟙 u.A) := by
  refine ⟨IsPullback.id_horiz u.f, fun t' x y ↦ ?_, fun i ↦ by simp, ?_⟩
  · refine (Category.comp_id _).trans ?_
    exact mul_val_congr u.L (Category.comp_id t').symm x y _ _ (Category.comp_id _).symm
      (Category.comp_id _).symm
  · exact locIsoOnBase_of_iso u.f ((Scheme.Modules.pullbackId u.A).app u.pol)

/-- Base-change morphisms compose.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `PolarisedAbelianScheme.IsPullback.trans`
and `Polarisation.LocIsoOnBase.pullback_of_comp_eq` (checked against source). -/
theorem IsLocalPullbackHom.comp {g d n : ℕ} {S S' S'' : Type} [CommRing S] [CommRing S']
    [CommRing S''] {σ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)}
    {τ : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S')}
    {u : PolarisedAbelianScheme g d n S} {v : PolarisedAbelianScheme g d n S'}
    {w : PolarisedAbelianScheme g d n S''} {c : v.A ⟶ u.A} {c' : w.A ⟶ v.A}
    (h : IsLocalPullbackHom σ u v c) (h' : IsLocalPullbackHom τ v w c') :
    IsLocalPullbackHom (τ ≫ σ) u w (c' ≫ c) := by
  obtain ⟨hc, hmul, hP, hpol⟩ := h
  obtain ⟨hc', hmul', hP', hpol'⟩ := h'
  refine ⟨hc'.paste_horiz hc, fun t' x y ↦ ?_, fun i ↦ ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ c) (hmul' t' x y)).trans ?_
    refine (hmul (t' ≫ τ) _ _).trans ?_
    exact mul_val_congr u.L (Category.assoc _ _ _) _ _ _ _ (Category.assoc _ _ _)
      (Category.assoc _ _ _)
  · rw [← Category.assoc, hP' i, Category.assoc, hP i, Category.assoc]
  · have h1 := Polarisation.LocIsoOnBase.pullback_of_comp_eq w.f c' τ hc'.w hpol
    exact (Polarisation.LocIsoOnBase.equivalence w.f).trans
      (locIsoOnBase_of_iso w.f ((Scheme.Modules.pullbackComp c' c).app u.pol).symm)
      ((Polarisation.LocIsoOnBase.equivalence w.f).trans h1 hpol')

/-- An FLT base change gives a base-change morphism.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `PolarisedAbelianScheme.IsPullback`
(checked against source). -/
theorem isLocalPullbackHom_of_isPullback {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S']
    {φ : S →+* S'} {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'}
    (h : PolarisedAbelianScheme.IsPullback φ u u') :
    ∃ c : u'.A ⟶ u.A, IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ)) u u' c := by
  obtain ⟨gA, hg, hmul, hP, ⟨e⟩⟩ := h
  exact ⟨gA, hg, hmul, hP, locIsoOnBase_of_iso u'.f e⟩

/-- An FLT isomorphism gives a base-change morphism along the identity of the base.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `PolarisedAbelianScheme.Iso`
(checked against source). -/
theorem isLocalPullbackHom_of_iso {g d n : ℕ} {S : Type} [CommRing S]
    {u u' : PolarisedAbelianScheme g d n S} (h : PolarisedAbelianScheme.Iso u' u) :
    ∃ c : u'.A ⟶ u.A, IsLocalPullbackHom (𝟙 _) u u' c := by
  obtain ⟨e, he, hmul, hP, hpol⟩ := h
  refine ⟨e.hom, IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩, fun t' x y ↦ ?_,
    fun i ↦ ?_, hpol⟩
  · refine (hmul t' x y).trans ?_
    exact mul_val_congr u.L (Category.comp_id t').symm _ _ _ _ rfl rfl
  · rw [hP i, Category.id_comp]

/-- **Rigidity of base-change morphisms.** Two base-change morphisms `u'.A ⟶ u.A` along the same
`Spec φ` are equal when `3 ≤ n` and `n` is invertible on the target base.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (checked against
source); Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §7.1, Thm. 7.9 (rigidity of level
structures; citation not checked against the text). -/
theorem isLocalPullbackHom_unique {g d n : ℕ} (hn : 3 ≤ n) {S S' : Type} [CommRing S] [CommRing S']
    (φ : S →+* S') (hn' : IsUnit ((n : ℕ) : S')) {u : PolarisedAbelianScheme g d n S}
    {u' : PolarisedAbelianScheme g d n S'} {c₁ c₂ : u'.A ⟶ u.A}
    (h₁ : IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ)) u u' c₁)
    (h₂ : IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ)) u u' c₂) : c₁ = c₂ := by
  obtain ⟨hc₁, hm₁, hP₁, hp₁⟩ := h₁
  obtain ⟨hc₂, hm₂, hP₂, hp₂⟩ := h₂
  exact PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally hn φ hn' u u'
    c₁ c₂ hc₁ hm₁ hP₁ hp₁ hc₂ hm₂ hP₂ hp₂

/-- **Transitions between affine pieces exist.** For affine opens `U ≤ V` of a fine moduli scheme
with pieces `XU`, `XV` classified by `Spec Γ(M, U) ⟶ M` and `Spec Γ(M, V) ⟶ M`, there is a
base-change morphism `XU.A ⟶ XV.A` along the restriction. Source: FLT port of
anthropics/fermats-last-theorem at 6e837e75, `PolarisedAbelianScheme.exists_isPullback_univ` and
`PolarisedAbelianScheme.Satisfying.IsFineModuli` (checked against source); Stacks Project, Tag 01LH
(relative gluing; citation not checked against the text). -/
theorem exists_transition {g d n : ℕ}
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    {U V : M.affineOpens} (h : U.1 ≤ V.1)
    (XU : PolarisedAbelianScheme.Satisfying g d n Q Γ(M, U.1))
    (hXU : (pt Γ(M, U.1) (U.2.fromSpec ≫ πM) XU).1 = U.2.fromSpec)
    (XV : PolarisedAbelianScheme.Satisfying g d n Q Γ(M, V.1))
    (hXV : (pt Γ(M, V.1) (V.2.fromSpec ≫ πM) XV).1 = V.2.fromSpec) :
    ∃ c : XU.val.A ⟶ XV.val.A,
      IsLocalPullbackHom (Spec.map (M.presheaf.map (homOfLE h).op)) XV.val XU.val c := by
  obtain ⟨u', hu'⟩ :=
    PolarisedAbelianScheme.exists_isPullback_univ (M.presheaf.map (homOfLE h).op).hom XV.val
  have hI : PolarisedAbelianScheme.Iso XU.val u' :=
    iso_restriction_of_isPullback hQ hM h XV hXV XU hXU u' hu'
  obtain ⟨c₁, hc₁⟩ := isLocalPullbackHom_of_isPullback hu'
  obtain ⟨e, he⟩ := isLocalPullbackHom_of_iso hI
  exact ⟨e ≫ c₁, (hc₁.comp he).congr_base (Category.id_comp _)⟩

/-- The restriction of the inverse `isoSpec` along an inclusion of affine opens.
Source: Mathlib `AlgebraicGeometry.IsAffineOpen.map_fromSpec` and `Scheme.homOfLE_ι` (checked
against Mathlib source). -/
theorem specMap_comp_isoSpec_inv {M : Scheme.{0}} {U V : M.affineOpens} (h : U.1 ≤ V.1) :
    Spec.map (M.presheaf.map (homOfLE h).op) ≫ V.2.isoSpec.inv = U.2.isoSpec.inv ≫ M.homOfLE h := by
  rw [← cancel_mono V.1.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι]
  exact V.2.map_fromSpec U.2 (homOfLE h).op

/-- The square of `Spec` of a restriction and the inverse `isoSpec` maps is a pullback square
(its vertical maps are isomorphisms).
Source: Mathlib `CategoryTheory.IsPullback.of_vert_isIso` and
`AlgebraicGeometry.IsAffineOpen.map_fromSpec` (checked against Mathlib source). -/
theorem isPullback_specMap_isoSpec_inv {M : Scheme.{0}} {U V : M.affineOpens} (h : U.1 ≤ V.1) :
    IsPullback (Spec.map (M.presheaf.map (homOfLE h).op)) U.2.isoSpec.inv V.2.isoSpec.inv
      (M.homOfLE h) :=
  IsPullback.of_vert_isIso ⟨specMap_comp_isoSpec_inv h⟩

section Gluing

variable {g d n : ℕ} {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
  {𝒪 : Type} [CommRing 𝒪] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
  {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
    PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}

/-- The chosen piece over an affine open `U`: an object over `Γ(M, U)` classified by
`Spec Γ(M, U) ⟶ M`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsFineModuli.pt_surjective` (checked against source). -/
-- choice-def: an object over Γ(M, U) chosen from the fine-moduli property (`exists_affinePiece`, from `pt_surjective`); `piece_pt` characterises it up to FLT isomorphism (`pt_injective`); the glued family built from the pieces is pinned by `gluedFamily_total`, `gluedFamily_pointIso` and `gluedFamily_fibreIso_spec`
def piece (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (U : M.affineOpens) : PolarisedAbelianScheme.Satisfying g d n Q Γ(M, U.1) :=
  (exists_affinePiece hM U).choose

/-- The chosen piece is classified by `Spec Γ(M, U) ⟶ M`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsFineModuli.pt_surjective` (checked against source). -/
theorem piece_pt (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (U : M.affineOpens) : (pt Γ(M, U.1) (U.2.fromSpec ≫ πM) (piece hM U)).1 = U.2.fromSpec :=
  (exists_affinePiece hM U).choose_spec

/-- The chosen transition morphism `(piece hM U).A ⟶ (piece hM V).A` for `U ≤ V`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.exists_isPullback_univ` (checked against source). -/
-- choice-def: a base-change morphism chosen from `exists_transition`; `transition_spec` characterises it, and it is unique for `3 ≤ n` with `n` a unit (rigidity, `isLocalPullbackHom_unique`); the glued family built from the transitions is pinned by `gluedFamily_total`, `gluedFamily_pointIso` and `gluedFamily_fibreIso_spec`
def transition
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    {U V : M.affineOpens} (h : U.1 ≤ V.1) : (piece hM U).val.A ⟶ (piece hM V).val.A :=
  (exists_transition hQ hM h (piece hM U) (piece_pt hM U) (piece hM V) (piece_pt hM V)).choose

/-- The chosen transition is a base-change morphism along the restriction.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.exists_isPullback_univ` (checked against source). -/
theorem transition_spec
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    {U V : M.affineOpens} (h : U.1 ≤ V.1) :
    IsLocalPullbackHom (Spec.map (M.presheaf.map (homOfLE h).op)) (piece hM V).val
      (piece hM U).val (transition hQ hM h) :=
  (exists_transition hQ hM h (piece hM U) (piece_pt hM U) (piece hM V) (piece_pt hM V)).choose_spec

/-- The transition of `U ≤ U` is the identity (rigidity).
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (checked against
source). -/
theorem transition_id (hn : 3 ≤ n)
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hn' : IsUnit ((n : ℕ) : 𝒪))
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) (U : M.affineOpens) :
    transition hQ hM (le_refl U.1) = 𝟙 _ := by
  have hU : IsUnit ((n : ℕ) : Γ(M, U.1)) := isUnit_natCast_of_spec_hom (U.2.fromSpec ≫ πM) hn'
  have hσ : Spec.map (M.presheaf.map (homOfLE (le_refl U.1)).op) = 𝟙 _ := by simp
  exact isLocalPullbackHom_unique hn (M.presheaf.map (homOfLE (le_refl U.1)).op).hom hU
    (transition_spec hQ hM (le_refl U.1)) ((isLocalPullbackHom_id _).congr_base hσ.symm)

/-- The transitions compose (rigidity).
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (checked against
source). -/
theorem transition_comp (hn : 3 ≤ n)
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hn' : IsUnit ((n : ℕ) : 𝒪))
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    {U V W : M.affineOpens} (h₁ : U.1 ≤ V.1) (h₂ : V.1 ≤ W.1) :
    transition hQ hM (h₁.trans h₂) = transition hQ hM h₁ ≫ transition hQ hM h₂ := by
  have hU : IsUnit ((n : ℕ) : Γ(M, U.1)) := isUnit_natCast_of_spec_hom (U.2.fromSpec ≫ πM) hn'
  have hσ : Spec.map (M.presheaf.map (homOfLE h₁).op) ≫ Spec.map (M.presheaf.map (homOfLE h₂).op) =
      Spec.map (M.presheaf.map (homOfLE (h₁.trans h₂)).op) := by
    rw [← Spec.map_comp, ← Functor.map_comp]
    rfl
  exact isLocalPullbackHom_unique hn (M.presheaf.map (homOfLE (h₁.trans h₂)).op).hom hU
    (transition_spec hQ hM (h₁.trans h₂))
    (((transition_spec hQ hM h₂).comp (transition_spec hQ hM h₁)).congr_base hσ)

/-- The pieces and transitions as a functor on the directed cover of `M` by its affine opens.
Source: Mathlib `AlgebraicGeometry.Scheme.Cover.RelativeGluingData` (Stacks Tag 01LH; checked
against Mathlib source); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (checked against
source). -/
def gluingFunctor (hn : 3 ≤ n)
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hn' : IsUnit ((n : ℕ) : 𝒪))
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) :
    M.directedAffineCover.I₀ ⥤ Scheme.{0} where
  obj U := (piece hM U).val.A
  map {U V} h := transition hQ hM (show U.1 ≤ V.1 from leOfHom h)
  map_id U := transition_id hn hQ hn' hM U
  map_comp {U V W} h₁ h₂ := transition_comp hn hQ hn' hM (show U.1 ≤ V.1 from leOfHom h₁)
    (show V.1 ≤ W.1 from leOfHom h₂)

/-- The structure morphisms of the pieces, as a natural transformation to the cover's diagram.
Source: Mathlib `AlgebraicGeometry.Scheme.Cover.RelativeGluingData` (Stacks Tag 01LH; checked
against Mathlib source). -/
def gluingNatTrans (hn : 3 ≤ n)
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hn' : IsUnit ((n : ℕ) : 𝒪))
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) :
    gluingFunctor hn hQ hn' hM ⟶ M.directedAffineCover.functorOfLocallyDirected where
  app U := (piece hM U).val.f ≫ U.2.isoSpec.inv
  naturality {U V} h := by
    obtain ⟨hc, _⟩ := transition_spec hQ hM (show U.1 ≤ V.1 from leOfHom h)
    change transition hQ hM (show U.1 ≤ V.1 from leOfHom h) ≫ (piece hM V).val.f ≫
        V.2.isoSpec.inv = ((piece hM U).val.f ≫ U.2.isoSpec.inv) ≫ M.homOfLE (leOfHom h)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.2.isoSpec.inv) hc.w).trans
      ((Category.assoc _ _ _).trans ((congrArg ((piece hM U).val.f ≫ ·)
        (specMap_comp_isoSpec_inv (leOfHom h))).trans (Category.assoc _ _ _).symm)))

/-- Every transition square is a pullback square.
Source: Mathlib `AlgebraicGeometry.Scheme.Cover.RelativeGluingData` (Stacks Tag 01LH; checked
against Mathlib source); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.exists_isPullback_univ` (checked against source). -/
theorem gluingNatTrans_equifibered (hn : 3 ≤ n)
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hn' : IsUnit ((n : ℕ) : 𝒪))
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) :
    (gluingNatTrans hn hQ hn' hM).Equifibered := by
  intro U V h
  obtain ⟨hc, _⟩ := transition_spec hQ hM (show U.1 ≤ V.1 from leOfHom h)
  exact hc.paste_vert (isPullback_specMap_isoSpec_inv (leOfHom h))

/-- **The relative gluing datum of the pieces** on the directed cover of `M` by its affine opens.
Source: Mathlib `AlgebraicGeometry.Scheme.Cover.RelativeGluingData` (Stacks Tag 01LH; checked
against Mathlib source); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsFineModuli` (checked against source). -/
def gluingData (hn : 3 ≤ n)
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hn' : IsUnit ((n : ℕ) : 𝒪))
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) :
    Scheme.Cover.RelativeGluingData M.directedAffineCover where
  functor := gluingFunctor hn hQ hn' hM
  natTrans := gluingNatTrans hn hQ hn' hM
  equifibered := gluingNatTrans_equifibered hn hQ hn' hM

end Gluing

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

end
