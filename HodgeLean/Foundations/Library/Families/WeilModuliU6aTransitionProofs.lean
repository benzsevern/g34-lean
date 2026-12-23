/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_CerednikDrinfeld_QM_exists_transition_isPullback_of_represents_qmStructure_affineOpens_satisfying.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_iso_of_polarisedAbelianScheme_iso.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_CerednikDrinfeld_QM_exists_transition_isPullback_of_represents_qmStructure_affineOpens_satisfying.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU6aDescentProofs
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyClassifying
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_iso_over_of_forall_schemeHomOver_equiv
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_Iso_baseChange
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_IsPullback_trans
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_Iso_refl_symm_trans
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_LocIsoOnBase_pullback_of_comp_eq
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_LocIsoOnBase_tensor
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_pullback_dual
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible

@[expose] public section

/-! # U6a (W3a.1): the representing schemes over the affine charts of a fine moduli form a compatible system, the body

Proof of `WeilModuli.weilStructure_exists_transition_affineOpens` (`WeilModuliU6aTransition.lean`). It
adapts FLT's `CerednikDrinfeld.QM.exists_transition_isPullback_of_represents_qmStructure_affineOpens_satisfying`
(anthropics/fermats-last-theorem at 6e837e75, its `P2M/Sol` file) to W1's `WeilStructure`, with
`WeilStructure.Represents` (W2 defs) in place of the three representability hypotheses `hnat`, `hsurjZ`, `hinjZ`.
The QM suppliers it calls are adapted here:

- `QMStructure.Iso.refl_symm_trans` (`iso_refl`, `iso_symm`, `iso_trans`): W1's isomorphisms carry the polarisation
  only locally on the base, so the inverse is a base-change morphism by FLT-port cancellation
  (`SatisfyingUniversalFamily.IsLocalPullbackHom.of_comp`);
- `QMStructure.ptZ_eq_of_iso_of_isPullback_of_isPullback` (`ptZ_eq_of_iso`): naturality of the point map along the
  identity; no level-point rigidity is needed, since a Weil structure has no level point;
- `QMStructure.Iso.of_isPullback_of_isPullback` (`iso_of_isPullback_of_isPullback`);
- `QMStructure.exists_iso_of_polarisedAbelianScheme_iso` (`exists_iso_of_polarisedAbelianScheme_iso`): the action is
  moved across the isomorphism with U5's `weilAct`; the QM node moves a canonical polarisation datum, while a Weil
  structure carries Rosati compatibility and symmetry of the polarisation itself, which only matches the transported
  one locally on the base. Both conditions are local on the base (`rosatiCompatible_of_locIsoOnBase`,
  `isSymmetric_of_locIsoOnBase`), through FLT's `Polarisation.LocIsoOnBase.pullback_of_comp_eq`,
  `Polarisation.LocIsoOnBase.tensor` and `Scheme.Modules.IsInvertible.pullback_dual`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU6aTransitionProofs

/-! ## Polarisation conditions are local on the base -/

/-- U6a step: duals of invertible modules that are locally isomorphic over the base are locally isomorphic.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Def. `Polarisation.LocIsoOnBase`
(`Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean`) and Thm. `Scheme.Modules.IsInvertible.pullback_dual`
(statements checked against source). -/
theorem locIsoOnBase_dual {R : Type} [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R))
    {M M' : A.Modules} (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (h : Polarisation.LocIsoOnBase f M M') :
    Polarisation.LocIsoOnBase f (Scheme.Modules.dual M) (Scheme.Modules.dual M') := by
  intro s
  obtain ⟨U, hsU, ⟨e⟩⟩ := h s
  obtain ⟨d⟩ := Scheme.Modules.IsInvertible.pullback_dual (f ⁻¹ᵁ U).ι hM
  obtain ⟨d'⟩ := Scheme.Modules.IsInvertible.pullback_dual (f ⁻¹ᵁ U).ι hM'
  exact ⟨U, hsU, ⟨d ≪≫ Scheme.Modules.dualMapIso e ≪≫ d'.symm⟩⟩

/-- U6a step: the Mumford bundles of locally isomorphic invertible modules are locally isomorphic over the base.
Source: FLT at 6e837e75, Def. `Polarisation.mumfordBundle` (`Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean`),
Thm. `Polarisation.LocIsoOnBase.tensor` and Thm. `Polarisation.LocIsoOnBase.pullback_of_comp_eq` (statements checked
against source). -/
theorem locIsoOnBase_mumfordBundle {R : Type} [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R))
    (L : RelativeGroupLaw R f) {M M' : A.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hM' : Scheme.Modules.IsInvertible M') (h : Polarisation.LocIsoOnBase f M M') :
    Polarisation.LocIsoOnBase (pullback.fst f f ≫ f) (Polarisation.mumfordBundle f L M)
      (Polarisation.mumfordBundle f L M') := by
  have hd := locIsoOnBase_dual f hM hM' h
  unfold Polarisation.mumfordBundle
  refine Polarisation.LocIsoOnBase.tensor ?_ (Polarisation.LocIsoOnBase.tensor ?_ ?_)
  · exact Polarisation.LocIsoOnBase.pullback_of_comp_eq (pullback.fst f f ≫ f) (Polarisation.addMor f L) (𝟙 _)
      (by rw [Polarisation.addMor_over, Category.comp_id]) h
  · exact Polarisation.LocIsoOnBase.pullback_of_comp_eq (pullback.fst f f ≫ f) (pullback.fst f f) (𝟙 _)
      (by rw [Category.comp_id]) hd
  · exact Polarisation.LocIsoOnBase.pullback_of_comp_eq (pullback.fst f f ≫ f) (pullback.snd f f) (𝟙 _)
      (by rw [Category.comp_id, pullback.condition]) hd

/-- U6a step: Rosati compatibility of an invertible module only depends on its class up to local isomorphism over
the base.
Source: FLT at 6e837e75, Def. `Polarisation.RosatiCompatible` (`Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean`)
and Thm. `Polarisation.LocIsoOnBase.equivalence` (statements checked against source). -/
theorem rosatiCompatible_of_locIsoOnBase {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) {I : Type} (ι : I → (A ⟶ A)) (hι : ∀ b, ι b ≫ f = f) (star : I → I)
    {M M' : A.Modules} (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (h : Polarisation.LocIsoOnBase f M M') (hros : Polarisation.RosatiCompatible f L M ι hι star) :
    Polarisation.RosatiCompatible f L M' ι hι star := by
  have hmb := locIsoOnBase_mumfordBundle f L hM hM' h
  have heq := Polarisation.LocIsoOnBase.equivalence (pullback.fst f f ≫ f)
  intro b
  have h1 := Polarisation.LocIsoOnBase.pullback_of_comp_eq (pullback.fst f f ≫ f)
    (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ ι b)
      (by rw [Category.assoc, hι]; exact pullback.condition)) (𝟙 _)
    (by rw [pullback.lift_fst_assoc, Category.comp_id]) hmb
  have h2 := Polarisation.LocIsoOnBase.pullback_of_comp_eq (pullback.fst f f ≫ f)
    (pullback.lift (pullback.fst f f ≫ ι (star b)) (pullback.snd f f)
      (by rw [Category.assoc, hι]; exact pullback.condition)) (𝟙 _)
    (by rw [pullback.lift_fst_assoc, Category.assoc, hι, Category.comp_id]) hmb
  exact heq.trans (heq.symm h1) (heq.trans (hros b) h2)

/-- U6a step: symmetry of a module only depends on its class up to local isomorphism over the base.
Source: FLT at 6e837e75, Def. `Polarisation.IsSymmetric` (`Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean`),
Thm. `Polarisation.LocIsoOnBase.pullback_of_comp_eq` and Thm. `Polarisation.LocIsoOnBase.equivalence` (statements
checked against source). -/
theorem isSymmetric_of_locIsoOnBase {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) {M M' : A.Modules} (h : Polarisation.LocIsoOnBase f M M')
    (hs : Polarisation.IsSymmetric f L M) : Polarisation.IsSymmetric f L M' := by
  have heq := Polarisation.LocIsoOnBase.equivalence f
  have h1 := Polarisation.LocIsoOnBase.pullback_of_comp_eq f (Polarisation.negMor f L) (𝟙 _)
    (by rw [Polarisation.negMor_over, Category.comp_id]) h
  unfold Polarisation.IsSymmetric at hs ⊢
  exact heq.trans (heq.symm h1) (heq.trans hs h)

/-! ## Isomorphisms of Weil structures -/

/-- U6a step: `Spec` of the identity.
Source: Mathlib `AlgebraicGeometry.Spec.map_id` (checked against Mathlib source). -/
theorem specMap_ofHom_id (T : Type) [CommRing T] : Spec.map (CommRingCat.ofHom (RingHom.id T)) = 𝟙 _ := by
  rw [show CommRingCat.ofHom (RingHom.id T) = 𝟙 (CommRingCat.of T) from rfl, Spec.map_id]

/-- U6a step: the inverse of an isomorphism that is a base-change morphism along the identity is one too.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `SatisfyingUniversalFamily.IsLocalPullbackHom.of_comp`
(this repository, `SatisfyingUniversalFamilyClassifying.lean`; checked against source). -/
theorem isLocalPullbackHom_inv {g d n : ℕ} {S : Type} [CommRing S] {u u' : PolarisedAbelianScheme g d n S}
    (e : u'.A ≅ u.A) (h : SatisfyingUniversalFamily.IsLocalPullbackHom (𝟙 _) u u' e.hom) :
    SatisfyingUniversalFamily.IsLocalPullbackHom (𝟙 _) u' u e.inv := by
  refine SatisfyingUniversalFamily.IsLocalPullbackHom.of_comp h ?_ ?_
  · rw [Iso.inv_hom_id, Category.id_comp]
    exact SatisfyingUniversalFamily.isLocalPullbackHom_id u
  · have hw := h.fst.w
    rw [Category.comp_id] at hw ⊢
    rw [← hw, Iso.inv_hom_id_assoc]

section Iso

variable {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}

/-- U6a step: isomorphism of Weil structures is reflexive.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.Iso.refl_symm_trans`, first clause (adapted from
`QMStructure` to `WeilStructure`; checked against source). -/
theorem iso_refl {S : Type} [CommRing S] {X : PolarisedAbelianScheme g d n S} (w : WeilStructure O star sig X) :
    WeilStructure.Iso w w :=
  ⟨Iso.refl X.A, SatisfyingUniversalFamily.isLocalPullbackHom_id X, fun x => by
    rw [Iso.refl_hom, Category.comp_id, Category.id_comp]⟩

/-- U6a step: isomorphism of Weil structures is symmetric.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.Iso.refl_symm_trans`, second clause (adapted from
`QMStructure` to `WeilStructure`; checked against source). -/
theorem iso_symm {S : Type} [CommRing S] {X X' : PolarisedAbelianScheme g d n S} {w : WeilStructure O star sig X}
    {w' : WeilStructure O star sig X'} (h : WeilStructure.Iso w w') : WeilStructure.Iso w' w := by
  obtain ⟨e, he, hact⟩ := h
  refine ⟨e.symm, isLocalPullbackHom_inv e he, fun x => ?_⟩
  rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hact, Iso.inv_hom_id_assoc]

/-- U6a step: isomorphism of Weil structures is transitive.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.Iso.refl_symm_trans`, third clause (adapted from
`QMStructure` to `WeilStructure`; checked against source). -/
theorem iso_trans {S : Type} [CommRing S] {X₁ X₂ X₃ : PolarisedAbelianScheme g d n S}
    {w₁ : WeilStructure O star sig X₁} {w₂ : WeilStructure O star sig X₂} {w₃ : WeilStructure O star sig X₃}
    (h₁ : WeilStructure.Iso w₁ w₂) (h₂ : WeilStructure.Iso w₂ w₃) : WeilStructure.Iso w₁ w₃ := by
  obtain ⟨e₁, he₁, hact₁⟩ := h₁
  obtain ⟨e₂, he₂, hact₂⟩ := h₂
  refine ⟨e₁ ≪≫ e₂, (he₂.comp he₁).congr_base (Category.id_comp _), fun x => ?_⟩
  change w₁.act x ≫ e₁.hom ≫ e₂.hom = (e₁.hom ≫ e₂.hom) ≫ w₃.act x
  rw [← Category.assoc (w₁.act x), hact₁, Category.assoc e₁.hom (w₂.act x), hact₂, Category.assoc]

/-- U6a step: isomorphic Weil structures on base changes of `X` have the same point in a representing scheme.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.ptZ_eq_of_iso_of_isPullback_of_isPullback`
(adapted from `QMStructure` to `WeilStructure`: naturality of the point map along the identity, no level point;
checked against source). -/
theorem ptZ_eq_of_iso {R : Type} [CommRing R] {X : PolarisedAbelianScheme g d n R} {Z : Scheme.{0}}
    {ζ : Z ⟶ Spec (CommRingCat.of R)}
    {ptZ : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T),
      PolarisedAbelianScheme.IsPullback φ X X' → WeilStructure O star sig X' →
        SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ}
    (hrep : WeilStructure.Represents O star sig X ζ ptZ) (T : Type) [CommRing T] (φ : R →+* T)
    (X' X'' : PolarisedAbelianScheme g d n T) (hX' : PolarisedAbelianScheme.IsPullback φ X X')
    (hX'' : PolarisedAbelianScheme.IsPullback φ X X'') (w' : WeilStructure O star sig X')
    (w'' : WeilStructure O star sig X'') (h : WeilStructure.Iso w' w'') :
    ptZ T φ X' hX' w' = ptZ T φ X'' hX'' w'' := by
  obtain ⟨e, he, hact⟩ := h
  have hpb : WeilStructure.IsPullback (RingHom.id T) w'' w' :=
    ⟨e.hom, he.congr_base (specMap_ofHom_id T).symm, hact⟩
  have hnat := hrep.nat T T φ φ (RingHom.id T) (RingHom.id_comp φ) X'' X' hX'' hX' w'' w' hpb
  apply Subtype.ext
  rw [hnat, specMap_ofHom_id, Category.id_comp]

/-- U6a step: base changes of isomorphic Weil structures along the same ring map are isomorphic.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.Iso.of_isPullback_of_isPullback` (adapted from
`QMStructure` to `WeilStructure`; checked against source). -/
theorem iso_of_isPullback_of_isPullback {S S' : Type} [CommRing S] [CommRing S'] (ψ : S →+* S')
    {X Y : PolarisedAbelianScheme g d n S} {X' Y' : PolarisedAbelianScheme g d n S'}
    {s : WeilStructure O star sig X} {t : WeilStructure O star sig Y} {s' : WeilStructure O star sig X'}
    {t' : WeilStructure O star sig Y'} (h : WeilStructure.Iso s t) (h₁ : WeilStructure.IsPullback ψ s s')
    (h₂ : WeilStructure.IsPullback ψ t t') : WeilStructure.Iso s' t' := by
  obtain ⟨e, he, hact⟩ := h
  obtain ⟨cs, hcs, hsact⟩ := h₁
  obtain ⟨ct, hct, htact⟩ := h₂
  have hw : (cs ≫ e.hom) ≫ Y.f = X'.f ≫ Spec.map (CommRingCat.ofHom ψ) := by
    rw [Category.assoc, he.fst.w, Category.comp_id, hcs.fst.w]
  let m : X'.A ⟶ Y'.A := hct.fst.lift (cs ≫ e.hom) X'.f hw
  have hm₁ : m ≫ ct = cs ≫ e.hom := hct.fst.lift_fst _ _ _
  have hm₂ : m ≫ Y'.f = X'.f := hct.fst.lift_snd _ _ _
  have hcomp : SatisfyingUniversalFamily.IsLocalPullbackHom (𝟙 _ ≫ Spec.map (CommRingCat.ofHom ψ)) Y X' (m ≫ ct) := by
    rw [hm₁, Category.id_comp]
    exact (he.comp hcs).congr_base (Category.comp_id _)
  have hmL : SatisfyingUniversalFamily.IsLocalPullbackHom (𝟙 _) Y' X' m :=
    SatisfyingUniversalFamily.IsLocalPullbackHom.of_comp hct hcomp (by rw [hm₂, Category.comp_id])
  have : IsIso m := hmL.fst.isIso_fst_of_isIso
  refine ⟨asIso m, hmL, fun x => ?_⟩
  change s'.act x ≫ m = m ≫ t'.act x
  apply hct.fst.hom_ext
  · simp only [Category.assoc]
    rw [hm₁, htact, ← Category.assoc m, hm₁, ← Category.assoc (s'.act x), hsact, Category.assoc cs (s.act x), hact,
      Category.assoc cs e.hom]
  · simp only [Category.assoc]
    rw [hm₂, t'.act_over, hm₂, s'.act_over]

/-- U6a step: a Weil structure moves across an isomorphism of polarised abelian schemes over the same base.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.exists_iso_of_polarisedAbelianScheme_iso`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_iso_of_polarisedAbelianScheme_iso.lean`;
adapted from `QMStructure` to `WeilStructure`: the action is U5's `weilAct` through the inverse isomorphism, Rosati
compatibility and symmetry are pulled back by FLT's Thm. `Polarisation.RosatiCompatible.pullback_of_isPullback` and
Thm. `Polarisation.IsSymmetric.pullback_of_isPullback` and moved along the local isomorphism of polarisations;
checked against source). -/
theorem exists_iso_of_polarisedAbelianScheme_iso {S : Type} [CommRing S] {X Y : PolarisedAbelianScheme g d n S}
    (h : PolarisedAbelianScheme.Iso X Y) (w : WeilStructure O star sig X) :
    ∃ w' : WeilStructure O star sig Y, WeilStructure.Iso w w' := by
  obtain ⟨e, he, hmul, hP, hpol⟩ := h
  have hinv : e.inv ≫ X.f = Y.f := by rw [← he, Iso.inv_hom_id_assoc]
  have hg0 : IsPullback e.inv Y.f X.f (𝟙 _) := IsPullback.of_horiz_isIso ⟨by rw [hinv, Category.comp_id]⟩
  have hg : IsPullback e.inv Y.f X.f (Spec.map (CommRingCat.ofHom (RingHom.id S))) := by
    rw [specMap_ofHom_id]
    exact hg0
  have hsq : WeilModuliU5Proofs.SqHom hg := by
    intro T t' x y
    let x₀ : SchemeHomOver t' X.f := ⟨x.1 ≫ e.inv, by rw [Category.assoc, hinv]; exact x.2⟩
    let y₀ : SchemeHomOver t' X.f := ⟨y.1 ≫ e.inv, by rw [Category.assoc, hinv]; exact y.2⟩
    have h1 : (Y.L.mul t' x y).1 = (X.L.mul t' x₀ y₀).1 ≫ e.hom := by
      rw [hmul t' x₀ y₀]
      refine WeilModuliU6aDescentProofs.mul_coe_congr Y.L rfl ?_ ?_
      · change x.1 = (x.1 ≫ e.inv) ≫ e.hom
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · change y.1 = (y.1 ≫ e.inv) ≫ e.hom
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact WeilModuliU6aDescentProofs.mul_coe_congr X.L (by rw [specMap_ofHom_id, Category.comp_id]) rfl rfl
  have hILPH : SatisfyingUniversalFamily.IsLocalPullbackHom (𝟙 _) Y X e.hom := by
    refine ⟨IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩, fun t' x y => ?_, fun i => ?_, hpol⟩
    · refine (hmul t' x y).trans ?_
      exact WeilModuliU6aDescentProofs.mul_coe_congr Y.L (Category.comp_id t').symm rfl rfl
    · rw [hP i, Category.id_comp]
  have heq := Polarisation.LocIsoOnBase.equivalence Y.f
  have h1 := Polarisation.LocIsoOnBase.pullback_of_comp_eq Y.f e.inv (𝟙 _) (by rw [hinv, Category.comp_id]) hpol
  let giso : (Scheme.Modules.pullback e.inv).obj ((Scheme.Modules.pullback e.hom).obj Y.pol) ≅ Y.pol :=
    (Scheme.Modules.pullbackComp e.inv e.hom).app Y.pol ≪≫ eqToIso (by rw [Iso.inv_hom_id]) ≪≫
      (Scheme.Modules.pullbackId Y.A).app Y.pol
  have hloc : Polarisation.LocIsoOnBase Y.f ((Scheme.Modules.pullback e.inv).obj X.pol) Y.pol :=
    heq.trans (heq.symm h1) (SatisfyingUniversalFamily.locIsoOnBase_of_iso Y.f giso)
  have hros : Polarisation.RosatiCompatible Y.f Y.L Y.pol (WeilModuliU5Proofs.weilAct hg w)
      (WeilModuliU5Proofs.weilAct_over w) star :=
    rosatiCompatible_of_locIsoOnBase Y.L _ _ star (Scheme.Modules.IsInvertible.pullback e.inv X.pol_isInvertible)
      Y.pol_isInvertible hloc
      (Polarisation.RosatiCompatible.pullback_of_isPullback S S (RingHom.id S) X.f X.L Y.f Y.L e.inv hg
        (fun t' x y => hsq t' x y) w.act w.act_over (WeilModuliU5Proofs.weilAct hg w)
        (WeilModuliU5Proofs.weilAct_over w) (WeilModuliU5Proofs.weilAct_gA w) star X.pol X.pol_isInvertible w.rosati)
  have hsym : Polarisation.IsSymmetric Y.f Y.L Y.pol :=
    isSymmetric_of_locIsoOnBase Y.L hloc
      (Polarisation.IsSymmetric.pullback_of_isPullback (RingHom.id S) hg X.L Y.L (fun t' x y => hsq t' x y) X.pol
        w.symmetric)
  let w' : WeilStructure O star sig Y :=
    { act := WeilModuliU5Proofs.weilAct hg w
      act_over := WeilModuliU5Proofs.weilAct_over w
      act_hom := fun x _ t' P Q => WeilModuliU5Proofs.weilAct_hom hsq w x t' P Q
      act_one := WeilModuliU5Proofs.weilAct_one w
      act_mul := WeilModuliU5Proofs.weilAct_mul w
      act_add := fun x y _ t' P => WeilModuliU5Proofs.weilAct_add hsq w x y t' P
      act_trace := fun k _ _ sk V _ _ _ τ hτinj hτrange hτadd hτsmul x Φ hΦ m hm =>
        WeilModuliU5Proofs.weilAct_trace sk τ hsq w hτinj hτrange hτadd hτsmul x Φ hΦ m hm
      rosati := hros
      symmetric := hsym }
  refine ⟨w', e, hILPH, fun x => ?_⟩
  change w.act x ≫ e.hom = e.hom ≫ WeilModuliU5Proofs.weilAct hg w x
  symm
  rw [← Iso.eq_inv_comp, ← Category.assoc, ← WeilModuliU5Proofs.weilAct_gA (hg := hg) w x, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end Iso

/-! ## Restriction of the chart objects -/

/-- U6a step: the restriction of the chart object over `U` to a smaller affine open `U'` is a chart object over `U'`,
unique up to isomorphism.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_CerednikDrinfeld_QM_exists_transition_isPullback_of_represents_qmStructure_affineOpens_satisfying.lean`,
lemma `PQH9.exists_isPullback_map_homOfLE_and_pt_eq_fromSpec_satisfying` (checked against source). -/
theorem exists_isPullback_map_homOfLE_and_pt_eq_fromSpec
    {g d n : ℕ} {B : Type} [CommRing B] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of B)}
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (hQbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (X : PolarisedAbelianScheme g d n S) (X' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ X X' → Q S X → Q S' X')
    {U U' : M.Opens} (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (hle : U' ≤ U)
    (X : PolarisedAbelianScheme g d n Γ(M, U)) (hXQ : Q Γ(M, U) X)
    (hX : (pt Γ(M, U) (hU.fromSpec ≫ πM) ⟨X, hXQ⟩).1 = hU.fromSpec) :
    ∃ (X' : PolarisedAbelianScheme g d n Γ(M, U')) (hX'Q : Q Γ(M, U') X'),
      PolarisedAbelianScheme.IsPullback (M.presheaf.map (homOfLE hle).op).hom X X' ∧
      (pt Γ(M, U') (hU'.fromSpec ≫ πM) ⟨X', hX'Q⟩).1 = hU'.fromSpec ∧
      ∀ (Y : PolarisedAbelianScheme g d n Γ(M, U')) (hYQ : Q Γ(M, U') Y),
        (pt Γ(M, U') (hU'.fromSpec ≫ πM) ⟨Y, hYQ⟩).1 = hU'.fromSpec → PolarisedAbelianScheme.Iso X' Y := by
  obtain ⟨X', hX'⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback (M.presheaf.map (homOfLE hle).op).hom X
  have hX'Q : Q _ X' := hQbc _ _ _ X X' hX' hXQ
  have hs : Spec.map (CommRingCat.ofHom (M.presheaf.map (homOfLE hle).op).hom) ≫ (hU.fromSpec ≫ πM) =
      hU'.fromSpec ≫ πM := by
    rw [CommRingCat.ofHom_hom, ← Category.assoc, hU.map_fromSpec hU' (homOfLE hle).op]
  have h := hM.pt_pullback Γ(M, U) Γ(M, U') (M.presheaf.map (homOfLE hle).op).hom (hU.fromSpec ≫ πM)
    (hU'.fromSpec ≫ πM) hs ⟨X, hXQ⟩ ⟨X', hX'Q⟩ hX'
  have hpt : (pt Γ(M, U') (hU'.fromSpec ≫ πM) ⟨X', hX'Q⟩).1 = hU'.fromSpec := by
    rw [h, hX, CommRingCat.ofHom_hom]
    exact hU.map_fromSpec hU' (homOfLE hle).op
  refine ⟨X', hX'Q, hX', hpt, fun Y hYQ hY => ?_⟩
  exact hM.pt_injective Γ(M, U') (hU'.fromSpec ≫ πM) ⟨X', hX'Q⟩ ⟨Y, hYQ⟩ (Subtype.ext (hpt.trans hY.symm))

/-! ## The body -/

/-- U6a body of `WeilModuli.weilStructure_exists_transition_affineOpens`: the schemes `Z U` representing Weil
structures on the chart objects `XU U` of a fine moduli `M` glue: there are transition maps `Z U ⟶ Z V` for affine
opens `U ≤ V`, functorial, cartesian over `M`, and compatible with the point maps.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
Thm. `CerednikDrinfeld.QM.exists_transition_isPullback_of_represents_qmStructure_affineOpens_satisfying`
(`Theorems/Thm_CerednikDrinfeld_QM_exists_transition_isPullback_of_represents_qmStructure_affineOpens_satisfying.lean`;
adapted from `QMStructure` to `WeilStructure`, with `WeilStructure.Represents` for `hnat`, `hsurjZ`, `hinjZ`; checked
against source). -/
theorem weilStructure_exists_transition_affineOpens_aux (O : Type) [CommRing O] (star : O → O) (sig : ℕ)
    {g d n : ℕ} (_hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (_hn' : IsUnit ((n : ℕ) : 𝒪))
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    (hQbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (X : PolarisedAbelianScheme g d n S) (X' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ X X' → Q S X → Q S' X')
    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪))
    (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM)
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (XU : ∀ U : M.affineOpens, PolarisedAbelianScheme g d n Γ(M, U))
    (hQU : ∀ U : M.affineOpens, Q Γ(M, U) (XU U))
    (hXU : ∀ U : M.affineOpens, (pt Γ(M, U) (U.2.fromSpec ≫ πM) ⟨XU U, hQU U⟩).1 = U.2.fromSpec)
    (Z : M.affineOpens → Scheme.{0}) (ζ : ∀ U : M.affineOpens, Z U ⟶ Spec (CommRingCat.of Γ(M, U)))
    (ptZ : ∀ (U : M.affineOpens) (T : Type) [CommRing T] (φ : Γ(M, U) →+* T)
      (X' : PolarisedAbelianScheme g d n T), PolarisedAbelianScheme.IsPullback φ (XU U) X' →
        WeilStructure O star sig X' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U))
    (_hζ : ∀ U, IsFinite (ζ U) ∧ LocallyOfFinitePresentation (ζ U))
    (hrep : ∀ U, WeilStructure.Represents O star sig (XU U) (ζ U) (ptZ U)) :
    ∃ (ρ : ∀ {U V : M.affineOpens}, U ≤ V → (Z U ⟶ Z V)),
      (∀ U : M.affineOpens, ρ (le_refl U) = 𝟙 (Z U)) ∧
      (∀ {U V W : M.affineOpens} (h₁ : U ≤ V) (h₂ : V ≤ W), ρ h₁ ≫ ρ h₂ = ρ (h₁.trans h₂)) ∧
      (∀ {U V : M.affineOpens} (h : U ≤ V),
        IsPullback (ρ h) (ζ U ≫ U.2.isoSpec.inv) (ζ V ≫ V.2.isoSpec.inv) (M.homOfLE h)) ∧
      (∀ {U V : M.affineOpens} (h : U ≤ V) (T : Type) [CommRing T] (φ : Γ(M, U) →+* T)
        (X' X'' : PolarisedAbelianScheme g d n T)
        (hX' : PolarisedAbelianScheme.IsPullback φ (XU U) X')
        (hX'' : PolarisedAbelianScheme.IsPullback
          (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (XU V) X'')
        (w' : WeilStructure O star sig X') (w'' : WeilStructure O star sig X''), WeilStructure.Iso w' w'' →
        (ptZ U T φ X' hX' w').1 ≫ ρ h =
          (ptZ V T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) X'' hX''
            w'').1) := by
  classical
  let PT : ∀ {U V : M.affineOpens}, U ≤ V → (Z U ⟶ Z V) → Prop := fun {U V} h r =>
    ∀ (T : Type) [CommRing T] (φ : Γ(M, U) →+* T) (X' X'' : PolarisedAbelianScheme g d n T)
      (hX' : PolarisedAbelianScheme.IsPullback φ (XU U) X')
      (hX'' : PolarisedAbelianScheme.IsPullback (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (XU V) X'')
      (s' : WeilStructure O star sig X') (s'' : WeilStructure O star sig X''), WeilStructure.Iso s' s'' →
      (ptZ U T φ X' hX' s').1 ≫ r = (ptZ V T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) X'' hX'' s'').1
  let SQ : ∀ {U V : M.affineOpens}, U ≤ V → (Z U ⟶ Z V) → Prop := fun {U V} h r =>
    IsPullback r (ζ U ≫ U.2.isoSpec.inv) (ζ V ≫ V.2.isoSpec.inv) (M.homOfLE h)
  have PT_id : ∀ U : M.affineOpens, PT (le_refl U) (𝟙 (Z U)) := by
    intro U T _ φ X' X'' hX' hX'' s' s'' hiso
    rw [Category.comp_id]
    have hres : (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ U.1 from (le_refl U))).op).hom = RingHom.id _ := by
      have : (homOfLE (show (U.1 : M.Opens) ≤ U.1 from le_refl U)) = 𝟙 _ := Subsingleton.elim _ _
      rw [this, op_id, M.presheaf.map_id]; rfl
    have hφ : φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ U.1 from (le_refl U))).op).hom = φ := by rw [hres, RingHom.comp_id]
    have hgen : ∀ (φ₁ φ₂ : Γ(M, U) →+* T) (e : φ₁ = φ₂) (h₁ : PolarisedAbelianScheme.IsPullback φ₁ (XU U) X''),
        (ptZ U T φ₁ X'' h₁ s'').1 = (ptZ U T φ₂ X'' (e ▸ h₁) s'').1 := by
      intro φ₁ φ₂ e h₁; subst e; rfl
    rw [hgen _ _ hφ hX'']
    congr 1
    exact ptZ_eq_of_iso (hrep U)
      T φ X' X'' hX' (hφ ▸ hX'') s' s'' hiso
  have PAS_iso_symm : ∀ {S : Type} [CommRing S] {u v : PolarisedAbelianScheme g d n S},
      PolarisedAbelianScheme.Iso u v → PolarisedAbelianScheme.Iso v u :=
    fun {S} _ {u v} h => (AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans (S := S)).2.1 u v h
  have W_iso_symm : ∀ {S : Type} [CommRing S] {X Y : PolarisedAbelianScheme g d n S}
      {s : WeilStructure O star sig X} {t : WeilStructure O star sig Y}, WeilStructure.Iso s t → WeilStructure.Iso t s :=
    fun {S} _ {X Y} {s t} h =>
      iso_symm h
  have W_iso_trans : ∀ {S : Type} [CommRing S] {X Y W : PolarisedAbelianScheme g d n S}
      {s : WeilStructure O star sig X} {t : WeilStructure O star sig Y} {w : WeilStructure O star sig W},
      WeilStructure.Iso s t → WeilStructure.Iso t w → WeilStructure.Iso s w :=
    fun {S} _ {X Y W} {s t w} h₁ h₂ =>
      iso_trans h₁ h₂
  have ptZ_congr : ∀ (U : M.affineOpens) (T : Type) [CommRing T] (φ₁ φ₂ : Γ(M, U) →+* T) (e : φ₁ = φ₂)
      (X'' : PolarisedAbelianScheme g d n T) (h₁ : PolarisedAbelianScheme.IsPullback φ₁ (XU U) X'')
      (h₂ : PolarisedAbelianScheme.IsPullback φ₂ (XU U) X'') (s'' : WeilStructure O star sig X''),
      (ptZ U T φ₁ X'' h₁ s'').1 = (ptZ U T φ₂ X'' h₂ s'').1 := by
    intro U T _ φ₁ φ₂ e X'' h₁ h₂ s''; subst e; rfl
  have res_comp : ∀ {U V W : M.affineOpens} (h₁ : U ≤ V) (h₂ : V ≤ W),
      ((M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h₁)).op).hom).comp (M.presheaf.map (homOfLE (show (V.1 : M.Opens) ≤ W.1 from h₂)).op).hom = (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ W.1 from (h₁.trans h₂))).op).hom := by
    intro U V W h₁ h₂
    rw [← CommRingCat.hom_comp, ← M.presheaf.map_comp, ← op_comp]
    rfl
  have PAS_iso_refl : ∀ {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S), PolarisedAbelianScheme.Iso u u :=
    fun {S} _ u => (AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans (S := S)).1 u
  have samePt_iso : ∀ (U : M.affineOpens) (T : Type) [CommRing T] (φ : Γ(M, U) →+* T)
      (X₁' X₂' : PolarisedAbelianScheme g d n T)
      (h₁ : PolarisedAbelianScheme.IsPullback φ (XU U) X₁') (h₂ : PolarisedAbelianScheme.IsPullback φ (XU U) X₂')
      (s₁ : WeilStructure O star sig X₁') (s₂ : WeilStructure O star sig X₂'),
      (ptZ U T φ X₁' h₁ s₁).1 = (ptZ U T φ X₂' h₂ s₂).1 → WeilStructure.Iso s₁ s₂ := by
    intro U T _ φ X₁' X₂' h₁ h₂ s₁ s₂ heq
    have hIso : PolarisedAbelianScheme.Iso X₁' X₂' :=
      AlgebraicGeometry.PolarisedAbelianScheme.Iso.baseChange φ (XU U) (XU U) X₁' X₂' (PAS_iso_refl (XU U)) h₁ h₂
    obtain ⟨s₁', hs₁'⟩ := exists_iso_of_polarisedAbelianScheme_iso hIso s₁
    have hpt : ptZ U T φ X₁' h₁ s₁ = ptZ U T φ X₂' h₂ s₁' :=
      ptZ_eq_of_iso (hrep U) T φ X₁' X₂' h₁ h₂ s₁ s₁' hs₁'
    have : s₁' = s₂ := (hrep U).inj T φ X₂' h₂ s₁' s₂ (Subtype.ext (by rw [← hpt]; exact heq))
    subst this
    exact hs₁'
  have partner : ∀ {U V : M.affineOpens} (h : U ≤ V) (T : Type) [CommRing T] (φ : Γ(M, U) →+* T)
      (X' : PolarisedAbelianScheme g d n T) (hX' : PolarisedAbelianScheme.IsPullback φ (XU U) X')
      (s' : WeilStructure O star sig X'),
      ∃ (X'' : PolarisedAbelianScheme g d n T)
        (hX'' : PolarisedAbelianScheme.IsPullback (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (XU V) X'')
        (s'' : WeilStructure O star sig X''), WeilStructure.Iso s' s'' := by
    intro U V h T _ φ X' hX' s'
    obtain ⟨X₁, -, hX₁pb, -, hX₁iso⟩ := exists_isPullback_map_homOfLE_and_pt_eq_fromSpec hM hQbc V.2 U.2 h (XU V) (hQU V) (hXU V)
    have hIso₁ : PolarisedAbelianScheme.Iso X₁ (XU U) := hX₁iso (XU U) (hQU U) (hXU U)
    obtain ⟨X'', hX''⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback φ X₁
    have hX''V : PolarisedAbelianScheme.IsPullback (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (XU V) X'' :=
      AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ (XU V) X₁ X'' hX₁pb hX''
    have hIso' : PolarisedAbelianScheme.Iso X' X'' :=
      PAS_iso_symm (AlgebraicGeometry.PolarisedAbelianScheme.Iso.baseChange φ X₁ (XU U) X'' X' hIso₁ hX'' hX')
    obtain ⟨s'', hs''⟩ := exists_iso_of_polarisedAbelianScheme_iso hIso' s'
    exact ⟨X'', hX''V, s'', hs''⟩
  have K1 : ∀ {U V : M.affineOpens} (h : U ≤ V) (r₁ r₂ : Z U ⟶ Z V), PT h r₁ → PT h r₂ → r₁ = r₂ := by
    intro U V h r₁ r₂ H₁ H₂
    apply (Z U).affineOpenCover.openCover.hom_ext
    intro i
    let Rᵢ : CommRingCat := (Z U).affineOpenCover.X i
    let x : Spec Rᵢ ⟶ Z U := (Z U).affineOpenCover.f i
    let φ' : CommRingCat.of Γ(M, U) ⟶ Rᵢ := Spec.preimage (x ≫ ζ U)
    have hφ' : Spec.map φ' = x ≫ ζ U := Spec.map_preimage _
    let φ : Γ(M, U) →+* Rᵢ := φ'.hom
    have hxφ : x ≫ ζ U = Spec.map (CommRingCat.ofHom φ) := by rw [CommRingCat.ofHom_hom, hφ']
    obtain ⟨X', hX'⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback φ (XU U)
    obtain ⟨s', hs'⟩ := (hrep U).surj Rᵢ φ X' hX' ⟨x, hxφ⟩
    obtain ⟨X'', hX'', s'', hiso⟩ := partner h Rᵢ φ X' hX' s'
    have e1 := H₁ Rᵢ φ X' X'' hX' hX'' s' s'' hiso
    have e2 := H₂ Rᵢ φ X' X'' hX' hX'' s' s'' hiso
    have hx : (ptZ U Rᵢ φ X' hX' s').1 = x := congrArg Subtype.val hs'
    change x ≫ r₁ = x ≫ r₂
    rw [← hx, e1, ← e2]
  have PT_comp : ∀ {U V W : M.affineOpens} (h₁ : U ≤ V) (h₂ : V ≤ W) (r₁ : Z U ⟶ Z V) (r₂ : Z V ⟶ Z W),
      PT h₁ r₁ → PT h₂ r₂ → PT (h₁.trans h₂) (r₁ ≫ r₂) := by
    intro U V W h₁ h₂ r₁ r₂ H₁ H₂ T _ φ X' X''' hX' hX''' s' s''' hiso
    obtain ⟨X₁, -, hX₁pb, -, hX₁iso⟩ := exists_isPullback_map_homOfLE_and_pt_eq_fromSpec hM hQbc V.2 U.2 h₁ (XU V) (hQU V) (hXU V)
    have hIso₁ : PolarisedAbelianScheme.Iso X₁ (XU U) := hX₁iso (XU U) (hQU U) (hXU U)
    obtain ⟨X'', hX''⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback φ X₁
    have hX''V : PolarisedAbelianScheme.IsPullback (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h₁)).op).hom) (XU V) X'' :=
      AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ (XU V) X₁ X'' hX₁pb hX''
    have hIso' : PolarisedAbelianScheme.Iso X' X'' :=
      PAS_iso_symm (AlgebraicGeometry.PolarisedAbelianScheme.Iso.baseChange φ X₁ (XU U) X'' X' hIso₁ hX'' hX')
    obtain ⟨s'', hs''⟩ := exists_iso_of_polarisedAbelianScheme_iso hIso' s'
    have e1 := H₁ T φ X' X'' hX' hX''V s' s'' hs''
    have hcast : PolarisedAbelianScheme.IsPullback ((φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h₁)).op).hom).comp (M.presheaf.map (homOfLE (show (V.1 : M.Opens) ≤ W.1 from h₂)).op).hom) (XU W) X''' := by
      rw [RingHom.comp_assoc, res_comp h₁ h₂]; exact hX'''
    have e2 := H₂ T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h₁)).op).hom) X'' X''' hX''V hcast s'' s''' (W_iso_trans (W_iso_symm hs'') hiso)
    rw [← Category.assoc, e1, e2]
    exact ptZ_congr W T _ _ (by rw [RingHom.comp_assoc, res_comp h₁ h₂]) X''' hcast hX''' s'''
  have W_iso_bc : ∀ {S S' : Type} [CommRing S] [CommRing S'] (ψ : S →+* S')
      {X Y : PolarisedAbelianScheme g d n S} {X' Y' : PolarisedAbelianScheme g d n S'}
      {s : WeilStructure O star sig X} {t : WeilStructure O star sig Y} {s' : WeilStructure O star sig X'} {t' : WeilStructure O star sig Y'},
      WeilStructure.Iso s t → WeilStructure.IsPullback ψ s s' → WeilStructure.IsPullback ψ t t' → WeilStructure.Iso s' t' :=
    fun {S S'} _ _ ψ {X Y X' Y'} {s t s' t'} h h₁ h₂ =>
      iso_of_isPullback_of_isPullback ψ h h₁ h₂
  have PAS_iso_trans : ∀ {S : Type} [CommRing S] {u v w : PolarisedAbelianScheme g d n S},
      PolarisedAbelianScheme.Iso u v → PolarisedAbelianScheme.Iso v w → PolarisedAbelianScheme.Iso u w :=
    fun {S} _ {u v w} h₁ h₂ => (AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans (S := S)).2.2 u v w h₁ h₂
  have K2 : ∀ {U V : M.affineOpens} (h : U ≤ V), ∃ r : Z U ⟶ Z V, SQ h r ∧ PT h r := by
    intro U V h
    let bV : Spec (CommRingCat.of Γ(M, U)) ⟶ Spec (CommRingCat.of Γ(M, V)) := Spec.map (CommRingCat.ofHom (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom)
    let ζ₂ : pullback (ζ V) bV ⟶ Spec (CommRingCat.of Γ(M, U)) := pullback.snd (ζ V) bV
    have hb : ∀ (T : Type) [CommRing T] (φ : Γ(M, U) →+* T),
        Spec.map (CommRingCat.ofHom φ) ≫ bV = Spec.map (CommRingCat.ofHom (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom)) := by
      intro T _ φ; change _ ≫ Spec.map _ = _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    choose Xc hXc using fun (T : Type) (_i : CommRing T) (φ : Γ(M, U) →+* T) => AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback φ (XU U)
    choose Yc hYc using fun (T : Type) (_i : CommRing T) (φ : Γ(M, U) →+* T) => AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (XU V)
    have IsoXY : ∀ (T : Type) (_i : CommRing T) (φ : Γ(M, U) →+* T), PolarisedAbelianScheme.Iso (Xc T _i φ) (Yc T _i φ) := by
      intro T _ φ
      obtain ⟨X₁, -, hX₁pb, -, hX₁iso⟩ := exists_isPullback_map_homOfLE_and_pt_eq_fromSpec hM hQbc V.2 U.2 h (XU V) (hQU V) (hXU V)
      obtain ⟨X₃, hX₃⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback φ X₁
      exact PAS_iso_trans
        (PAS_iso_symm (AlgebraicGeometry.PolarisedAbelianScheme.Iso.baseChange φ X₁ (XU U) X₃ (Xc T _ φ) (hX₁iso (XU U) (hQU U) (hXU U)) hX₃ (hXc T _ φ)))
        (AlgebraicGeometry.PolarisedAbelianScheme.Iso.baseChange _ (XU V) (XU V) X₃ (Yc T _ φ) (PAS_iso_refl (XU V))
          (AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ (XU V) X₁ X₃ hX₁pb hX₃) (hYc T _ φ))
    choose sOf hsOf using fun (T : Type) (_i : CommRing T) (φ : Γ(M, U) →+* T)
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U)) => (hrep U).surj T φ (Xc T _i φ) (hXc T _i φ) x
    choose tOf htOf using fun (T : Type) (_i : CommRing T) (φ : Γ(M, U) →+* T)
      (y : SchemeHomOver (Spec.map (CommRingCat.ofHom (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom))) (ζ V)) =>
        (hrep V).surj T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (Yc T _i φ) (hYc T _i φ) y
    choose fwd hfwd using fun (T : Type) (_i : CommRing T) (φ : Γ(M, U) →+* T) (s' : WeilStructure O star sig (Xc T _i φ)) =>
      exists_iso_of_polarisedAbelianScheme_iso (IsoXY T _i φ) s'
    choose bwd hbwd using fun (T : Type) (_i : CommRing T) (φ : Γ(M, U) →+* T) (t : WeilStructure O star sig (Yc T _i φ)) =>
      exists_iso_of_polarisedAbelianScheme_iso (PAS_iso_symm (IsoXY T _i φ)) t
    let F : ∀ (T : Type) [CommRing T] (φ : Γ(M, U) →+* T),
        SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U) → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₂ :=
      fun T _ φ x => ⟨pullback.lift (ptZ V T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (Yc T _ φ) (hYc T _ φ) (fwd T _ φ (sOf T _ φ x))).1
          (Spec.map (CommRingCat.ofHom φ))
          (by rw [(ptZ V T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (Yc T _ φ) (hYc T _ φ) (fwd T _ φ (sOf T _ φ x))).2, hb]),
        pullback.lift_snd _ _ _⟩
    let G : ∀ (T : Type) [CommRing T] (φ : Γ(M, U) →+* T),
        SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₂ → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U) :=
      fun T _ φ z => ptZ U T φ (Xc T _ φ) (hXc T _ φ)
        (bwd T _ φ (tOf T _ φ ⟨z.1 ≫ pullback.fst (ζ V) bV, by rw [Category.assoc, pullback.condition, ← Category.assoc, z.2, hb]⟩))
    have hFG : ∀ (T : Type) [CommRing T] (φ : Γ(M, U) →+* T) (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U)),
        G T φ (F T φ x) = x := by
      intro T _ φ x
      have hy : (⟨(F T φ x).1 ≫ pullback.fst (ζ V) bV, by
            rw [Category.assoc, pullback.condition, ← Category.assoc, (F T φ x).2, hb]⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom))) (ζ V)) =
          ptZ V T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (Yc T _ φ) (hYc T _ φ) (fwd T _ φ (sOf T _ φ x)) :=
        Subtype.ext (pullback.lift_fst _ _ _)
      have ht : tOf T _ φ ⟨(F T φ x).1 ≫ pullback.fst (ζ V) bV, by
            rw [Category.assoc, pullback.condition, ← Category.assoc, (F T φ x).2, hb]⟩ =
          fwd T _ φ (sOf T _ φ x) :=
        (hrep V).inj T _ (Yc T _ φ) (hYc T _ φ) _ _ ((htOf T _ φ _).trans hy)
      change ptZ U T φ (Xc T _ φ) (hXc T _ φ) (bwd T _ φ (tOf T _ φ ⟨(F T φ x).1 ≫ pullback.fst (ζ V) bV, _⟩)) = x
      rw [ht]
      exact (ptZ_eq_of_iso (hrep U) T φ _ _ (hXc T _ φ) (hXc T _ φ)
        (sOf T _ φ x) _ (W_iso_trans (hfwd T _ φ _) (hbwd T _ φ _))).symm.trans (hsOf T _ φ x)
    have hGF : ∀ (T : Type) [CommRing T] (φ : Γ(M, U) →+* T) (z : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₂),
        F T φ (G T φ z) = z := by
      intro T _ φ z
      apply Subtype.ext
      change pullback.lift (ptZ V T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (Yc T _ φ) (hYc T _ φ) (fwd T _ φ (sOf T _ φ (G T φ z)))).1
          (Spec.map (CommRingCat.ofHom φ)) _ = z.1
      have hs : sOf T _ φ (G T φ z) = bwd T _ φ (tOf T _ φ ⟨z.1 ≫ pullback.fst (ζ V) bV, by
            rw [Category.assoc, pullback.condition, ← Category.assoc, z.2, hb]⟩) :=
        (hrep U).inj T φ (Xc T _ φ) (hXc T _ φ) _ _ (hsOf T _ φ (G T φ z))
      have hpt : ptZ V T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (Yc T _ φ) (hYc T _ φ) (fwd T _ φ (sOf T _ φ (G T φ z))) =
          ptZ V T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (Yc T _ φ) (hYc T _ φ) (tOf T _ φ ⟨z.1 ≫ pullback.fst (ζ V) bV, by
            rw [Category.assoc, pullback.condition, ← Category.assoc, z.2, hb]⟩) := by
        rw [hs]
        exact (ptZ_eq_of_iso (hrep V) T _ _ _ (hYc T _ φ) (hYc T _ φ) _ _
          (W_iso_trans (hbwd T _ φ _) (hfwd T _ φ _))).symm
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hpt, htOf]
      · rw [pullback.lift_snd, z.2]
    let e : ∀ (T : Type) [CommRing T] (φ : Γ(M, U) →+* T),
        SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U) ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₂ :=
      fun T _ φ => ⟨F T φ, G T φ, hFG T φ, hGF T φ⟩
    have he : ∀ (T T' : Type) [CommRing T] [CommRing T'] (φ : Γ(M, U) →+* T) (ψ : T →+* T')
        (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U)),
        (e T' (ψ.comp φ) ⟨Spec.map (CommRingCat.ofHom ψ) ≫ x.1, by
            rw [Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ (e T φ x).1 := by
      intro T T' _ _ φ ψ x
      let x' : SchemeHomOver (Spec.map (CommRingCat.ofHom (ψ.comp φ))) (ζ U) :=
        ⟨Spec.map (CommRingCat.ofHom ψ) ≫ x.1, by rw [Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩
      let s₀ := sOf T _ φ x
      let t₀ := fwd T _ φ s₀
      let s'c := sOf T' _ (ψ.comp φ) x'
      let t' := fwd T' _ (ψ.comp φ) s'c
      change pullback.lift (ptZ V T' ((ψ.comp φ).comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (Yc T' _ (ψ.comp φ)) (hYc T' _ (ψ.comp φ)) t').1 _ _ =
        Spec.map (CommRingCat.ofHom ψ) ≫ pullback.lift (ptZ V T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (Yc T _ φ) (hYc T _ φ) t₀).1 _ _
      obtain ⟨Xcψ, hXcψ⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback ψ (Xc T _ φ)
      have hXcψU : PolarisedAbelianScheme.IsPullback (ψ.comp φ) (XU U) Xcψ := AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ (XU U) (Xc T _ φ) Xcψ (hXc T _ φ) hXcψ
      obtain ⟨sψ, hsψ⟩ := WeilStructure.exists_isPullback ψ hXcψ s₀
      obtain ⟨Ycψ, hYcψ⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback ψ (Yc T _ φ)
      have hYcψV : PolarisedAbelianScheme.IsPullback (ψ.comp (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom)) (XU V) Ycψ :=
        AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ (XU V) (Yc T _ φ) Ycψ (hYc T _ φ) hYcψ
      obtain ⟨tψ, htψ⟩ := WeilStructure.exists_isPullback ψ hYcψ t₀
      have nU := (hrep U).nat T T' φ (ψ.comp φ) ψ rfl (Xc T _ φ) Xcψ (hXc T _ φ) hXcψU s₀ sψ hsψ
      have nV := (hrep V).nat T T' (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (ψ.comp (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom)) ψ rfl (Yc T _ φ) Ycψ (hYc T _ φ) hYcψV t₀ tψ htψ
      have a1 : (ptZ U T' (ψ.comp φ) (Xc T' _ (ψ.comp φ)) (hXc T' _ (ψ.comp φ)) s'c).1 = Spec.map (CommRingCat.ofHom ψ) ≫ x.1 :=
        congrArg Subtype.val (hsOf T' _ (ψ.comp φ) x')
      have a2 : (ptZ U T φ (Xc T _ φ) (hXc T _ φ) s₀).1 = x.1 := congrArg Subtype.val (hsOf T _ φ x)
      have i1 : WeilStructure.Iso s'c sψ :=
        samePt_iso U T' (ψ.comp φ) _ _ (hXc T' _ (ψ.comp φ)) hXcψU s'c sψ (by rw [a1, nU, a2])
      have i2 : WeilStructure.Iso sψ tψ := W_iso_bc ψ (hfwd T _ φ s₀) hsψ htψ
      have i3 : WeilStructure.Iso t' tψ := W_iso_trans (W_iso_trans (W_iso_symm (hfwd T' _ (ψ.comp φ) s'c)) i1) i2
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← nV]
        have hcast : PolarisedAbelianScheme.IsPullback (ψ.comp (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom)) (XU V) (Yc T' _ (ψ.comp φ)) := by
          rw [← RingHom.comp_assoc]; exact hYc T' _ (ψ.comp φ)
        rw [ptZ_congr V T' ((ψ.comp φ).comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (ψ.comp (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom)) (RingHom.comp_assoc _ _ _).symm
          (Yc T' _ (ψ.comp φ)) (hYc T' _ (ψ.comp φ)) hcast t']
        exact congrArg Subtype.val
          (ptZ_eq_of_iso (hrep V) T' _ _ _ hcast hYcψV t' tψ i3)
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    obtain ⟨ε, hε₁, hε₂, -⟩ := AlgebraicGeometry.Scheme.exists_iso_over_of_forall_schemeHomOver_equiv (ζ U) ζ₂ e he
    refine ⟨ε.hom ≫ pullback.fst (ζ V) bV, ?_, ?_⟩
    ·
      have sq1 : IsPullback ε.hom (ζ U) ζ₂ (𝟙 _) := IsPullback.of_horiz_isIso ⟨by rw [hε₁, Category.comp_id]⟩
      have sq2 : IsPullback (pullback.fst (ζ V) bV) ζ₂ (ζ V) bV := IsPullback.of_hasPullback _ _
      have sq12 : IsPullback (ε.hom ≫ pullback.fst (ζ V) bV) (ζ U) (ζ V) bV := by
        simpa using sq1.paste_horiz sq2
      have hbot : bV ≫ V.2.isoSpec.inv = U.2.isoSpec.inv ≫ M.homOfLE h := by
        change Spec.map (CommRingCat.ofHom (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) ≫
          V.2.isoSpec.inv = _
        rw [CommRingCat.ofHom_hom]
        exact SatisfyingUniversalFamily.specMap_comp_isoSpec_inv (show (U.1 : M.Opens) ≤ V.1 from h)
      have sq3 : IsPullback bV U.2.isoSpec.inv V.2.isoSpec.inv (M.homOfLE h) := IsPullback.of_vert_isIso ⟨hbot⟩
      exact sq12.paste_vert sq3
    ·
      intro T _ φ X' X'' hX' hX'' s' s'' hiso
      rw [← Category.assoc, hε₂ T φ (ptZ U T φ X' hX' s')]
      change (pullback.lift (ptZ V T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (Yc T _ φ) (hYc T _ φ)
          (fwd T _ φ (sOf T _ φ (ptZ U T φ X' hX' s')))).1 _ _) ≫ pullback.fst (ζ V) bV = _
      rw [pullback.lift_fst]
      have i1 : WeilStructure.Iso (sOf T _ φ (ptZ U T φ X' hX' s')) s' :=
        samePt_iso U T φ _ _ (hXc T _ φ) hX' _ _ (congrArg Subtype.val (hsOf T _ φ (ptZ U T φ X' hX' s')))
      have i2 : WeilStructure.Iso (fwd T _ φ (sOf T _ φ (ptZ U T φ X' hX' s'))) s'' :=
        W_iso_trans (W_iso_trans (W_iso_symm (hfwd T _ φ _)) i1) hiso
      exact congrArg Subtype.val
        (ptZ_eq_of_iso (hrep V) T _ _ _ (hYc T _ φ) hX'' _ _ i2)
  have key : ∀ {U V : M.affineOpens} (h : U ≤ V), ∃ r : Z U ⟶ Z V, SQ h r ∧ PT h r ∧ ∀ r' : Z U ⟶ Z V, PT h r' → r' = r := by
    intro U V h
    obtain ⟨r, hSQ, hPT⟩ := K2 h
    exact ⟨r, hSQ, hPT, fun r' h' => K1 h r' r h' hPT⟩
  refine ⟨fun h => (key h).choose, fun U => ?_, fun h₁ h₂ => ?_, fun h => (key h).choose_spec.1, fun h => ?_⟩
  · exact ((key (le_refl U)).choose_spec.2.2 _ (PT_id U)).symm
  · exact (key (h₁.trans h₂)).choose_spec.2.2 _
      (PT_comp h₁ h₂ _ _ (key h₁).choose_spec.2.1 (key h₂).choose_spec.2.1)
  · exact (key h).choose_spec.2.1

end HodgeLean.Foundations.Library.Families.WeilModuliU6aTransitionProofs

end
