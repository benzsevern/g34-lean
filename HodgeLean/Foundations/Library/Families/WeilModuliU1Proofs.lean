/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_closedImmersionBySections_of_topologicalKrullDim.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_CerednikDrinfeld_QM_exists_representsLatticeActions_of_closedImmersionBySections_of_topologicalKrullDim.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU1Table
public import HodgeLean.Ported.FLT.Definitions.Def_SheafOfModules_MonoidalV2
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_eq_of_isPullback
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_geomFibreH0Finrank_tensorPow_eq_pow_mul_of_hom_of_closedImmersionBySections

@[expose] public section

/-! # U1 (W2-A1): `O`-actions on group pullbacks are represented, with closed quasi-compact pieces; the body

Proof of `WeilModuli.weilAction_exists_represents_pieces` (`WeilModuliU1.lean`). The proof adapts FLT's chain
(anthropics/fermats-last-theorem at 6e837e75, `P2M/Sol` files) from QM lattice actions (`LatticeAction Λ`, a lattice
`Λ` in a quaternion algebra with a basis of size `2 * 2`) to Weil actions (`WeilAction O`, a commutative ring `O` with
a finite `ℤ`-basis `β : Fin r → O`):

- `weilAction_exists_represents_pieces_aux` ← FLT's
  `CerednikDrinfeld.QM.exists_representsLatticeActions_of_closedImmersionBySections_of_topologicalKrullDim`: the scheme
  `H` of group homomorphisms of base changes of `(f, L)` to `(f, L)`, with its Hilbert-polynomial pieces (the ported
  `RelativeGroupLaw.exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections`), and the degree count of
  `𝓛^d ⊗ φ^*𝓛^d` (the ported `RelativeGroupLaw.geomFibreH0Finrank_tensorPow_eq_pow_mul_of_hom_of_closedImmersionBySections`)
  turn Hilbert-polynomial pieces `C e · X^gA` into pieces of fixed `h⁰`.
- `weilAction_exists_represents_pieces_of_represents_homScheme` ← FLT's
  `CerednikDrinfeld.QM.exists_representsLatticeActions_of_represents_homScheme`: from such an `H`, the scheme `E` of
  Weil actions is the table scheme of `H` for the multiplication table of `β` (`WeilModuliU1Table`), and its pieces
  are intersections of preimages of pieces of `H`.
- The helpers (FLT's namespace `B1HAssembly`) transport points and endomorphisms along a group pullback `g : A' ⟶ A`
  of `(f, L)` along `Spec φ` to maps from the chosen pullback into `A`. They mention `O` only in the `Model` section.

Each declaration is public in this file's namespace (house visibility rule).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra
open GoodReductionJacobian
open CerednikDrinfeld.QM (pushPt mapPt mapPt_coe)
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU1Proofs

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc

section Transport

variable {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'}
  {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} {L : RelativeGroupLaw R f}
  {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')} {L' : RelativeGroupLaw R' f'} {g : A' ⟶ A}

/-- U1 step helper: a group pullback is a pullback square.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.isPullback` (checked against source). -/
theorem isPullback_of_isGroupPullback (hg : IsGroupPullback φ L L' g) : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)) :=
  hg.elim fun h _ => h

/-- U1 step helper: a group pullback carries the group law of the base change to the given one.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.mul_comp_g` (checked against source). -/
theorem mul_comp_g (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (P Q : SchemeHomOver t' f') :
    (L'.mul t' P Q).1 ≫ g =
      (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
        ⟨P.1 ≫ g, by rw [Category.assoc, (isPullback_of_isGroupPullback hg).w, ← Category.assoc, P.2]⟩
        ⟨Q.1 ≫ g, by rw [Category.assoc, (isPullback_of_isGroupPullback hg).w, ← Category.assoc, Q.2]⟩).1 :=
  hg.elim fun _ h => h t' P Q

/-- U1 step helper: the comparison isomorphism of a group pullback with the chosen pullback.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.κ` (checked against source). -/
noncomputable def pullbackIsoOf (hg : IsGroupPullback φ L L' g) : A' ≅ pullback f (Spec.map (CommRingCat.ofHom φ)) :=
  (isPullback_of_isGroupPullback hg).isoPullback

/-- U1 step helper: the comparison isomorphism of a group pullback with the chosen pullback (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.κ_hom_fst` (checked against source). -/
@[scoped simp] theorem pullbackIsoOf_hom_fst (hg : IsGroupPullback φ L L' g) :
    (pullbackIsoOf hg).hom ≫ pullback.fst f (Spec.map (CommRingCat.ofHom φ)) = g :=
  (isPullback_of_isGroupPullback hg).isoPullback_hom_fst

/-- U1 step helper: the comparison isomorphism of a group pullback with the chosen pullback (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.κ_hom_snd` (checked against source). -/
@[scoped simp] theorem pullbackIsoOf_hom_snd (hg : IsGroupPullback φ L L' g) :
    (pullbackIsoOf hg).hom ≫ pullback.snd f (Spec.map (CommRingCat.ofHom φ)) = f' :=
  (isPullback_of_isGroupPullback hg).isoPullback_hom_snd

/-- U1 step helper: the comparison isomorphism of a group pullback with the chosen pullback (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.κ_inv_g` (checked against source). -/
@[scoped simp] theorem pullbackIsoOf_inv_g (hg : IsGroupPullback φ L L' g) :
    (pullbackIsoOf hg).inv ≫ g = pullback.fst f (Spec.map (CommRingCat.ofHom φ)) :=
  (isPullback_of_isGroupPullback hg).isoPullback_inv_fst

/-- U1 step helper: the comparison isomorphism of a group pullback with the chosen pullback (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.κ_inv_f'` (checked against source). -/
@[scoped simp] theorem pullbackIsoOf_inv_f' (hg : IsGroupPullback φ L L' g) :
    (pullbackIsoOf hg).inv ≫ f' = pullback.snd f (Spec.map (CommRingCat.ofHom φ)) :=
  (isPullback_of_isGroupPullback hg).isoPullback_inv_snd

/-- U1 step helper: the comparison isomorphism of a group pullback with the chosen pullback (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.κ_hom_fst_assoc` (checked against source). -/
@[scoped simp] theorem pullbackIsoOf_hom_fst_assoc (hg : IsGroupPullback φ L L' g) {Z : Scheme.{0}} (h : A ⟶ Z) :
    (pullbackIsoOf hg).hom ≫ pullback.fst f (Spec.map (CommRingCat.ofHom φ)) ≫ h = g ≫ h := by
  rw [← Category.assoc, pullbackIsoOf_hom_fst]

/-- U1 step helper: the comparison isomorphism of a group pullback with the chosen pullback (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.κ_hom_snd_assoc` (checked against source). -/
@[scoped simp] theorem pullbackIsoOf_hom_snd_assoc (hg : IsGroupPullback φ L L' g) {Z : Scheme.{0}} (h : Spec (CommRingCat.of R') ⟶ Z) :
    (pullbackIsoOf hg).hom ≫ pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ h = f' ≫ h := by
  rw [← Category.assoc, pullbackIsoOf_hom_snd]

/-- U1 step helper: the comparison isomorphism of a group pullback with the chosen pullback (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.κ_inv_g_assoc` (checked against source). -/
@[scoped simp] theorem pullbackIsoOf_inv_g_assoc (hg : IsGroupPullback φ L L' g) {Z : Scheme.{0}} (h : A ⟶ Z) :
    (pullbackIsoOf hg).inv ≫ g ≫ h = pullback.fst f (Spec.map (CommRingCat.ofHom φ)) ≫ h := by
  rw [← Category.assoc, pullbackIsoOf_inv_g]

/-- U1 step helper: the comparison isomorphism of a group pullback with the chosen pullback (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.κ_inv_f'_assoc` (checked against source). -/
@[scoped simp] theorem pullbackIsoOf_inv_f'_assoc (hg : IsGroupPullback φ L L' g) {Z : Scheme.{0}} (h : Spec (CommRingCat.of R') ⟶ Z) :
    (pullbackIsoOf hg).inv ≫ f' ≫ h = pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ h := by
  rw [← Category.assoc, pullbackIsoOf_inv_f']

/-- U1 step helper: a point of the base change, composed down to the given group scheme.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.gPt` (checked against source). -/
def gPt (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (P : SchemeHomOver t' f') : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f :=
  ⟨P.1 ≫ g, by rw [Category.assoc, (isPullback_of_isGroupPullback hg).w, ← Category.assoc, P.2]⟩

/-- U1 step helper: a point of the base change, composed down to the given group scheme (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.gPt_val` (checked against source). -/
@[scoped simp] theorem gPt_val (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (P : SchemeHomOver t' f') : (gPt hg t' P).1 = P.1 ≫ g := rfl

/-- U1 step helper: a point of the given group scheme over the base change, lifted to the base change.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.liftPt` (checked against source). -/
noncomputable def liftPt (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (Q : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f) : SchemeHomOver t' f' :=
  ⟨pullback.lift Q.1 t' Q.2 ≫ (pullbackIsoOf hg).inv, by rw [Category.assoc, pullbackIsoOf_inv_f', pullback.lift_snd]⟩

/-- U1 step helper: a point of the given group scheme over the base change, lifted to the base change (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.liftPt_val` (checked against source). -/
@[scoped simp] theorem liftPt_val (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (Q : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f) :
    (liftPt hg t' Q).1 = pullback.lift Q.1 t' Q.2 ≫ (pullbackIsoOf hg).inv := rfl

/-- U1 step helper: a point of the base change, composed down to the given group scheme (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.gPt_liftPt` (checked against source). -/
theorem gPt_liftPt (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (Q : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f) : gPt hg t' (liftPt hg t' Q) = Q :=
  Subtype.ext (by simp)

/-- U1 step helper: a point of the base change, composed down to the given group scheme (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.gPt_injective` (checked against source). -/
theorem gPt_injective (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R'))
    {P Q : SchemeHomOver t' f'} (h : gPt hg t' P = gPt hg t' Q) : P = Q :=
  Subtype.ext ((isPullback_of_isGroupPullback hg).hom_ext (congrArg Subtype.val h) (by rw [P.2, Q.2]))

/-- U1 step helper: transport along a group pullback (a rewriting lemma).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.val_eq_of_comp_g_eq` (checked against source). -/
theorem val_eq_of_comp_g_eq (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of R')}
    {P Q : SchemeHomOver t' f'} (h : P.1 ≫ g = Q.1 ≫ g) : P = Q :=
  Subtype.ext ((isPullback_of_isGroupPullback hg).hom_ext h (by rw [P.2, Q.2]))

/-- U1 step helper: a point of the given group scheme over the base change, lifted to the base change (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.liftPt_gPt` (checked against source). -/
theorem liftPt_gPt (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (P : SchemeHomOver t' f') : liftPt hg t' (gPt hg t' P) = P :=
  gPt_injective hg t' (gPt_liftPt hg t' _)

/-- U1 step helper: a point of the base change, composed down to the given group scheme (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.gPt_surjective` (checked against source). -/
theorem gPt_surjective (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (Q : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f) : ∃ P, Q = gPt hg t' P :=
  ⟨liftPt hg t' Q, (gPt_liftPt hg t' Q).symm⟩

/-- U1 step helper: transport along a group pullback (a rewriting lemma).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.lift_comp_κ_inv` (checked against source). -/
theorem lift_comp_pullbackIsoOf_inv (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (P : SchemeHomOver t' f') (w : (P.1 ≫ g) ≫ f = t' ≫ Spec.map (CommRingCat.ofHom φ)) :
    pullback.lift (P.1 ≫ g) t' w ≫ (pullbackIsoOf hg).inv = P.1 :=
  congrArg Subtype.val (liftPt_gPt hg t' P)

/-- U1 step helper: a point of the base change, composed down to the given group scheme (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.gPt_mul` (checked against source). -/
theorem gPt_mul (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (P Q : SchemeHomOver t' f') :
    gPt hg t' (L'.mul t' P Q) = L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ)) (gPt hg t' P) (gPt hg t' Q) :=
  Subtype.ext (mul_comp_g hg t' P Q)

/-- U1 step helper: a group pullback of a commutative group law is commutative.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.isCommutative` (checked against source). -/
theorem isCommutative (hg : IsGroupPullback φ L L' g) (hc : L.IsCommutative) : L'.IsCommutative :=
  fun t' x y => gPt_injective hg t' (by rw [gPt_mul, gPt_mul]; exact hc _ _ _)

/-- U1 step helper: an endomorphism of the base change, as a point of the given group scheme over the chosen pullback.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.Ψ` (checked against source). -/
noncomputable def endTransport (hg : IsGroupPullback φ L L' g) (P : SchemeHomOver f' f') :
    SchemeHomOver (pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ)) f :=
  gPt hg _ (GoodReductionJacobian.schemeHomOverComp (pullbackIsoOf hg).inv (pullbackIsoOf_inv_f' hg) P)

/-- U1 step helper: an endomorphism of the base change, as a point of the given group scheme over the chosen pullback (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.Ψ_val` (checked against source). -/
@[scoped simp] theorem endTransport_val (hg : IsGroupPullback φ L L' g) (P : SchemeHomOver f' f') :
    (endTransport hg P).1 = ((pullbackIsoOf hg).inv ≫ P.1) ≫ g := rfl

/-- U1 step helper: an endomorphism of the base change, as a point of the given group scheme over the chosen pullback (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.Ψ_mul` (checked against source). -/
theorem endTransport_mul (hg : IsGroupPullback φ L L' g) (P Q : SchemeHomOver f' f') :
    endTransport hg (L'.mul f' P Q) = L.mul _ (endTransport hg P) (endTransport hg Q) := by
  unfold endTransport
  rw [L'.mul_natural f' _ (pullbackIsoOf hg).inv (pullbackIsoOf_inv_f' hg), gPt_mul]

/-- U1 step helper: an endomorphism of the base change, as a point of the given group scheme over the chosen pullback (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.Ψ_injective` (checked against source). -/
theorem endTransport_injective (hg : IsGroupPullback φ L L' g) {P Q : SchemeHomOver f' f'} (h : endTransport hg P = endTransport hg Q) : P = Q := by
  have h1 := gPt_injective hg _ h
  have h2 : (pullbackIsoOf hg).inv ≫ P.1 = (pullbackIsoOf hg).inv ≫ Q.1 := congrArg Subtype.val h1
  exact Subtype.ext ((cancel_epi (pullbackIsoOf hg).inv).mp h2)

/-- U1 step helper: transport along a group pullback (a rewriting lemma).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.lift_Ψ` (checked against source). -/
theorem lift_endTransport (hg : IsGroupPullback φ L L' g) (P : SchemeHomOver f' f')
    (w : (endTransport hg P).1 ≫ f = pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ)) :
    pullback.lift (endTransport hg P).1 (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) w =
      (pullbackIsoOf hg).inv ≫ P.1 ≫ (pullbackIsoOf hg).hom := by
  apply pullback.hom_ext
  · simp
  · simp only [pullback.lift_snd, Category.assoc, pullbackIsoOf_hom_snd]
    rw [P.2, pullbackIsoOf_inv_f']

/-- U1 step helper: the endomorphism of the base change defined by a map from the chosen pullback.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.eOf` (checked against source). -/
noncomputable def endOfMap (hg : IsGroupPullback φ L L' g) (χ : pullback f (Spec.map (CommRingCat.ofHom φ)) ⟶ A)
    (hχ : χ ≫ f = pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ)) :
    SchemeHomOver f' f' :=
  ⟨(pullbackIsoOf hg).hom ≫ pullback.lift χ _ hχ ≫ (pullbackIsoOf hg).inv, by simp⟩

/-- U1 step helper: an endomorphism of the base change, as a point of the given group scheme over the chosen pullback (a rewriting lemma for it).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.Ψ_eOf` (checked against source). -/
theorem endTransport_endOfMap (hg : IsGroupPullback φ L L' g) (χ : pullback f (Spec.map (CommRingCat.ofHom φ)) ⟶ A)
    (hχ : χ ≫ f = pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ)) :
    endTransport hg (endOfMap hg χ hχ) = ⟨χ, hχ⟩ :=
  Subtype.ext (by simp [endOfMap])

end Transport

section Clauses

variable {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
  {r : ℕ}

/-- U1 step helper: a map from a base change of `A` to `A` respects the group laws on points.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.IsHomW` (checked against source). -/
def IsHomW (L : RelativeGroupLaw R f) (S' : Type) [CommRing S']
    (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
    (χ : pullback f s ⟶ A) (hχ : χ ≫ f = pullback.snd f s ≫ s) : Prop :=
  ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
    pullback.lift (L.mul (t' ≫ s) P Q).1 t' (L.mul (t' ≫ s) P Q).2 ≫ χ =
      (L.mul (t' ≫ s)
        ⟨pullback.lift P.1 t' P.2 ≫ χ, by rw [Category.assoc, hχ, ← Category.assoc, pullback.lift_snd]⟩
        ⟨pullback.lift Q.1 t' Q.2 ≫ χ, by rw [Category.assoc, hχ, ← Category.assoc, pullback.lift_snd]⟩).1

/-- U1 step helper: `r` maps from a base change of `A` to `A` satisfy the multiplication table `c` and the unit row `u`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.TableW` (checked against source). -/
def TableW (L : RelativeGroupLaw R f) (hc : L.IsCommutative) (S' : Type) [CommRing S']
    (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
    (c : Fin r → Fin r → Fin r → ℤ) (u : Fin r → ℤ)
    (φ : Fin r → (pullback f s ⟶ A)) (hφ : ∀ j, φ j ≫ f = pullback.snd f s ≫ s) : Prop :=
  letI := L.pointCommGroup hc (pullback.snd f s ≫ s)
  (∀ j k : Fin r,
      (∏ l, (⟨φ l, hφ l⟩ : SchemeHomOver (pullback.snd f s ≫ s) f) ^ (c j k l)) =
        ⟨pullback.lift (φ k) (pullback.snd f s) (hφ k) ≫ φ j, by rw [Category.assoc, hφ j, ← Category.assoc, pullback.lift_snd]⟩) ∧
    (∏ l, (⟨φ l, hφ l⟩ : SchemeHomOver (pullback.snd f s ≫ s) f) ^ (u l)) = ⟨pullback.fst f s, pullback.condition⟩

/-- U1 step helper: the group law depends only on the underlying morphisms.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.mul_congr_val` (checked against source). -/
theorem mul_congr_val (L : RelativeGroupLaw R f) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R))
    {P P' Q Q' : SchemeHomOver t f} (hP : P.1 = P'.1) (hQ : Q.1 = Q'.1) :
    (L.mul t P Q).1 = (L.mul t P' Q').1 := by
  rw [Subtype.ext hP, Subtype.ext hQ]

end Clauses

section ClausesE

variable {S' : Type} [CommRing S'] {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of S')}
  {r : ℕ}

/-- U1 step helper: an endomorphism over the base respects the group law on points.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.IsHomE` (checked against source). -/
def IsHomE (L' : RelativeGroupLaw S' f') (e : A' ⟶ A') (he : e ≫ f' = f') : Prop :=
  ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t f'),
    pushPt e he (L'.mul t P Q) = L'.mul t (pushPt e he P) (pushPt e he Q)

/-- U1 step helper: `r` endomorphisms over the base satisfy the multiplication table `c` and the unit row `u`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.TableE` (checked against source). -/
def TableE (L' : RelativeGroupLaw S' f') (hc' : L'.IsCommutative)
    (c : Fin r → Fin r → Fin r → ℤ) (u : Fin r → ℤ)
    (e : Fin r → (A' ⟶ A')) (he : ∀ j, e j ≫ f' = f') : Prop :=
  letI := L'.pointCommGroup hc' f'
  (∀ j k : Fin r, (∏ l, (⟨e l, he l⟩ : SchemeHomOver f' f') ^ (c j k l)) =
      ⟨e k ≫ e j, by rw [Category.assoc, he, he]⟩) ∧
    (∏ l, (⟨e l, he l⟩ : SchemeHomOver f' f') ^ (u l)) = ⟨𝟙 A', Category.id_comp _⟩

end ClausesE

section Transport2

variable {r : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'}
  {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} {L : RelativeGroupLaw R f}
  {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')} {L' : RelativeGroupLaw R' f'} {g : A' ⟶ A}

/-- U1 step helper: transport along a group pullback (a rewriting lemma).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.lift_comp_κ_inv_assoc` (checked against source). -/
@[scoped simp] theorem lift_comp_pullbackIsoOf_inv_assoc (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (P : SchemeHomOver t' f')
    (w : (P.1 ≫ g) ≫ f = t' ≫ Spec.map (CommRingCat.ofHom φ)) {Z : Scheme.{0}} (h : A' ⟶ Z) :
    pullback.lift (P.1 ≫ g) t' w ≫ (pullbackIsoOf hg).inv ≫ h = P.1 ≫ h := by
  rw [← Category.assoc, lift_comp_pullbackIsoOf_inv]

/-- U1 step helper: transport along a group pullback (a rewriting lemma).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.lift_mul_gPt` (checked against source). -/
theorem lift_mul_gPt (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R'))
    (P Q : SchemeHomOver t f')
    (w : (L.mul (t ≫ Spec.map (CommRingCat.ofHom φ)) (gPt hg t P) (gPt hg t Q)).1 ≫ f =
      t ≫ Spec.map (CommRingCat.ofHom φ)) :
    pullback.lift (L.mul (t ≫ Spec.map (CommRingCat.ofHom φ)) (gPt hg t P) (gPt hg t Q)).1 t w ≫ (pullbackIsoOf hg).inv =
      (L'.mul t P Q).1 := by
  rw [← cancel_mono (pullbackIsoOf hg).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullbackIsoOf_hom_fst]
    exact (mul_comp_g hg t P Q).symm
  · rw [pullback.lift_snd, Category.assoc, pullbackIsoOf_hom_snd, (L'.mul t P Q).2]

/-- U1 step helper: transport along a group pullback (a rewriting lemma).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.lift_mul_gPt_assoc` (checked against source). -/
@[scoped simp] theorem lift_mul_gPt_assoc (hg : IsGroupPullback φ L L' g) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R'))
    (P Q : SchemeHomOver t f')
    (w : (L.mul (t ≫ Spec.map (CommRingCat.ofHom φ)) (gPt hg t P) (gPt hg t Q)).1 ≫ f =
      t ≫ Spec.map (CommRingCat.ofHom φ)) {Z : Scheme.{0}} (h : A' ⟶ Z) :
    pullback.lift (L.mul (t ≫ Spec.map (CommRingCat.ofHom φ)) (gPt hg t P) (gPt hg t Q)).1 t w ≫ (pullbackIsoOf hg).inv ≫ h =
      (L'.mul t P Q).1 ≫ h := by
  rw [← Category.assoc, lift_mul_gPt]

/-- U1 step helper: an endomorphism of the base change respects the group law iff its transport does.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.isHomW_iff` (checked against source). -/
theorem isHomW_iff (hg : IsGroupPullback φ L L' g) (e : SchemeHomOver f' f')
    (χ : pullback f (Spec.map (CommRingCat.ofHom φ)) ⟶ A)
    (hχ : χ ≫ f = pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ))
    (hΨ : (endTransport hg e).1 = χ) :
    IsHomW L R' (Spec.map (CommRingCat.ofHom φ)) χ hχ ↔ IsHomE L' e.1 e.2 := by
  subst hΨ
  constructor
  · intro H T t P' Q'
    apply val_eq_of_comp_g_eq hg
    have H1 := H T t (gPt hg t P') (gPt hg t Q')
    simp only [endTransport_val, gPt_val, Category.assoc, lift_comp_pullbackIsoOf_inv_assoc, lift_mul_gPt_assoc] at H1
    rw [mapPt_coe, Category.assoc, H1, mul_comp_g hg]
    exact mul_congr_val L _ (by simp) (by simp)
  · intro H T t P Q
    obtain ⟨P', rfl⟩ := gPt_surjective hg t P
    obtain ⟨Q', rfl⟩ := gPt_surjective hg t Q
    simp only [endTransport_val, gPt_val, Category.assoc, lift_comp_pullbackIsoOf_inv_assoc, lift_mul_gPt_assoc]
    have H1 := congrArg (fun Z : SchemeHomOver t f' => Z.1 ≫ g) (H t P' Q')
    simp only [mapPt_coe, Category.assoc] at H1
    rw [H1, mul_comp_g hg]
    exact mul_congr_val L _ (by simp) (by simp)

/-- U1 step helper: transport along a group pullback (a rewriting lemma).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.lift_eq_of_Ψ` (checked against source). -/
theorem lift_eq_of_endTransport (hg : IsGroupPullback φ L L' g) (P : SchemeHomOver f' f')
    (χ : pullback f (Spec.map (CommRingCat.ofHom φ)) ⟶ A)
    (hχ : χ ≫ f = pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ))
    (hΨ : (endTransport hg P).1 = χ) :
    pullback.lift χ (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) hχ = (pullbackIsoOf hg).inv ≫ P.1 ≫ (pullbackIsoOf hg).hom := by
  subst hΨ; exact lift_endTransport hg P hχ

/-- U1 step helper: the table identities transport from endomorphisms of the base change to maps into `A`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.tableW_of_tableE` (checked against source). -/
theorem tableW_of_tableE (hg : IsGroupPullback φ L L' g) (hc : L.IsCommutative)
    (c : Fin r → Fin r → Fin r → ℤ) (u : Fin r → ℤ)
    (e : Fin r → SchemeHomOver f' f')
    (H : TableE L' (isCommutative hg hc) c u (fun l => (e l).1) (fun l => (e l).2)) :
    TableW L hc R' (Spec.map (CommRingCat.ofHom φ)) c u (fun l => (endTransport hg (e l)).1) (fun l => (endTransport hg (e l)).2) := by
  let iE : CommGroup (SchemeHomOver f' f') := L'.pointCommGroup (isCommutative hg hc) f'
  let iW : CommGroup (SchemeHomOver (pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ)) f) :=
    L.pointCommGroup hc _
  let ΨH : SchemeHomOver f' f' →* SchemeHomOver (pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ)) f :=
    MonoidHom.mk' (endTransport hg) (fun P Q => endTransport_mul hg P Q)
  have hΨH : ∀ P, ΨH P = endTransport hg P := fun _ => rfl
  obtain ⟨Hc, Hu⟩ := H
  refine ⟨fun j k => ?_, ?_⟩
  · have h1 := congrArg ΨH (Hc j k)
    rw [map_prod] at h1
    simp only [map_zpow] at h1
    simp only [hΨH] at h1
    beta_reduce
    refine h1.trans (Subtype.ext ?_)
    dsimp only
    rw [lift_endTransport hg (e k)]
    simp
  · have h1 := congrArg ΨH Hu
    rw [map_prod] at h1
    simp only [map_zpow] at h1
    simp only [hΨH] at h1
    beta_reduce
    refine h1.trans (Subtype.ext ?_)
    simp

/-- U1 step helper: the table identities transport back from maps into `A` to endomorphisms of the base change.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.tableE_of_tableW` (checked against source). -/
theorem tableE_of_tableW (hg : IsGroupPullback φ L L' g) (hc : L.IsCommutative)
    (c : Fin r → Fin r → Fin r → ℤ) (u : Fin r → ℤ)
    (e : Fin r → SchemeHomOver f' f')
    (χ : Fin r → (pullback f (Spec.map (CommRingCat.ofHom φ)) ⟶ A))
    (hχ : ∀ j, χ j ≫ f = pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ))
    (hΨ : ∀ j, endTransport hg (e j) = ⟨χ j, hχ j⟩)
    (H : TableW L hc R' (Spec.map (CommRingCat.ofHom φ)) c u χ hχ) :
    TableE L' (isCommutative hg hc) c u (fun l => (e l).1) (fun l => (e l).2) := by
  let iE : CommGroup (SchemeHomOver f' f') := L'.pointCommGroup (isCommutative hg hc) f'
  let iW : CommGroup (SchemeHomOver (pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ)) f) :=
    L.pointCommGroup hc _
  let ΨH : SchemeHomOver f' f' →* SchemeHomOver (pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ)) f :=
    MonoidHom.mk' (endTransport hg) (fun P Q => endTransport_mul hg P Q)
  have hinj : Function.Injective ΨH := fun P Q h => endTransport_injective hg h
  have hΨ' : ∀ l, ΨH ⟨(e l).1, (e l).2⟩ = ⟨χ l, hχ l⟩ := hΨ
  have hΨv : ∀ l, (endTransport hg (e l)).1 = χ l := fun l => congrArg Subtype.val (hΨ l)
  obtain ⟨Hc, Hu⟩ := H
  refine ⟨fun j k => hinj ?_, hinj ?_⟩
  · rw [map_prod]
    simp only [map_zpow, hΨ']
    refine (Hc j k).trans (Subtype.ext ?_)
    show pullback.lift (χ k) _ (hχ k) ≫ χ j = (endTransport hg ⟨(e k).1 ≫ (e j).1, _⟩).1
    rw [lift_eq_of_endTransport hg (e k) (χ k) (hχ k) (hΨv k), ← hΨv j]
    simp
  · rw [map_prod]
    simp only [map_zpow, hΨ']
    refine Hu.trans (Subtype.ext ?_)
    show pullback.fst f _ = (endTransport hg ⟨𝟙 A', _⟩).1
    simp

end Transport2

section Model

variable {O : Type} [CommRing O] {r : ℕ} (β : Fin r → O)
variable {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'}
  {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} {L : RelativeGroupLaw R f}
  {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')} {L' : RelativeGroupLaw R' f'} {g : A' ⟶ A}

/-- U1 step helper: the endomorphism `act (β j)` of a Weil action, as a point of `A'` over `A'`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `P2M/Sol/S_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`,
`B1HAssembly.actPt` (checked against source), for `WeilAction O`. -/
def basisActPt (X' : WeilAction O f' L') (j : Fin r) : SchemeHomOver f' f' :=
  ⟨X'.act (β j), X'.act_over (β j)⟩

/-- U1 step helper: the underlying morphism of `basisActPt`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, `B1HAssembly.actPt_val` (checked against source). -/
@[scoped simp] theorem basisActPt_val (X' : WeilAction O f' L') (j : Fin r) :
    (basisActPt β X' j).1 = X'.act (β j) := rfl

/-- U1 step helper: the `r`-tuple of maps from the chosen pullback into `A` defined by a Weil action on a group
pullback: the transports of `act (β j)`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, `B1HAssembly.tup` (checked against source), for `WeilAction O`. -/
def tup (hg : IsGroupPullback φ L L' g) (X' : WeilAction O f' L') (j : Fin r) :
    pullback f (Spec.map (CommRingCat.ofHom φ)) ⟶ A :=
  (endTransport hg (basisActPt β X' j)).1

/-- U1 step helper: the formula for `tup`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, `B1HAssembly.tup_def` (checked against source). -/
theorem tup_def (hg : IsGroupPullback φ L L' g) (X' : WeilAction O f' L') (j : Fin r) :
    tup β hg X' j = ((pullbackIsoOf hg).inv ≫ X'.act (β j)) ≫ g := rfl

/-- U1 step helper: each map of `tup` lies over the base.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, `B1HAssembly.tup_over` (checked against source). -/
theorem tup_over (hg : IsGroupPullback φ L L' g) (X' : WeilAction O f' L') (j : Fin r) :
    tup β hg X' j ≫ f = pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ) :=
  (endTransport hg (basisActPt β X' j)).2

/-- U1 step helper: each map of `tup` respects the group laws.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, `B1HAssembly.tup_hom` (checked against source). -/
theorem tup_hom (hg : IsGroupPullback φ L L' g) (X' : WeilAction O f' L') (j : Fin r) :
    IsHomW L R' (Spec.map (CommRingCat.ofHom φ)) (tup β hg X' j) (tup_over β hg X' j) :=
  (isHomW_iff hg (basisActPt β X' j) _ _ rfl).mpr (X'.act_hom (β j))

/-- U1 step helper: `tup` satisfies the multiplication table of `β`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, `B1HAssembly.tup_table` (checked against source), for
`WeilAction O`, with `WeilModuliU1Table.weilAction_table_and_existsUnique_of_table` in place of
`LatticeAction.table_and_existsUnique_of_table`. -/
theorem tup_table (hg : IsGroupPullback φ L L' g) (hc : L.IsCommutative)
    (hβ : ∀ x : O, ∃! c : Fin r → ℤ, x = ∑ j, c j • β j)
    (c : Fin r → Fin r → Fin r → ℤ) (hcH : ∀ j k : Fin r, β j * β k = ∑ l, c j k l • β l)
    (u : Fin r → ℤ) (huH : (1 : O) = ∑ l, u l • β l) (X' : WeilAction O f' L') :
    TableW L hc R' (Spec.map (CommRingCat.ofHom φ)) c u (tup β hg X') (tup_over β hg X') :=
  tableW_of_tableE hg hc c u (basisActPt β X')
    ((WeilModuliU1Table.weilAction_table_and_existsUnique_of_table O β hβ c hcH u huH f' L'
      (isCommutative hg hc)).1 X')

/-- U1 step helper: `tup` is compatible with a further group pullback carrying compatible Weil actions.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, `B1HAssembly.baseChange_tup` (checked against source), for
`WeilAction O`. -/
theorem baseChange_tup (hg : IsGroupPullback φ L L' g) (X' : WeilAction O f' L')
    {R'' : Type} [CommRing R''] (ψ : R' →+* R'') {A'' : Scheme.{0}} {f'' : A'' ⟶ Spec (CommRingCat.of R'')}
    {L'' : RelativeGroupLaw R'' f''} {g'' : A'' ⟶ A} (hg'' : IsGroupPullback (ψ.comp φ) L L'' g'')
    (X'' : WeilAction O f'' L'') (h : A'' ⟶ A') (hh : IsGroupPullback ψ L' L'' h) (hhg : h ≫ g = g'')
    (hX : ∀ x : O, X''.act x ≫ h = h ≫ X'.act x)
    (w : pullback.fst f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) ≫ f =
      (pullback.snd f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) ≫ Spec.map (CommRingCat.ofHom ψ)) ≫
        Spec.map (CommRingCat.ofHom φ)) (j : Fin r) :
    pullback.lift (pullback.fst f (Spec.map (CommRingCat.ofHom (ψ.comp φ))))
        (pullback.snd f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) ≫ Spec.map (CommRingCat.ofHom ψ)) w ≫
          tup β hg X' j =
      tup β hg'' X'' j := by
  have key : pullback.lift (pullback.fst f (Spec.map (CommRingCat.ofHom (ψ.comp φ))))
      (pullback.snd f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) ≫ Spec.map (CommRingCat.ofHom ψ)) w ≫
        (pullbackIsoOf hg).inv =
      (pullbackIsoOf hg'').inv ≫ h := by
    rw [← cancel_mono (pullbackIsoOf hg).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, Category.assoc, pullbackIsoOf_hom_fst, hhg, pullbackIsoOf_inv_g]
    · rw [pullback.lift_snd, Category.assoc, Category.assoc, pullbackIsoOf_hom_snd,
        (isPullback_of_isGroupPullback hh).w, ← Category.assoc, pullbackIsoOf_inv_f']
  rw [tup_def, tup_def, ← Category.assoc, ← Category.assoc, key]
  simp only [Category.assoc]
  rw [show h ≫ X'.act (β j) ≫ g = X''.act (β j) ≫ g'' by rw [← Category.assoc, ← hX, Category.assoc, hhg]]

/-- U1 step helper: the geometric-fibre `h⁰` of `𝓛 ⊗ act(β j)^*𝓛` on a group pullback equals that of
`𝓛 ⊗ (tup j)^*𝓛` on the chosen pullback.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, `B1HAssembly.geomFibreH0Finrank_model_eq` (checked against
source), for `WeilAction O`. -/
theorem geomFibreH0Finrank_model_eq (hg : IsGroupPullback φ L L' g) (X' : WeilAction O f' L') (𝓛 : A.Modules)
    (j : Fin r) (k : Type) [Field k] (sk : R' →+* k) :
    Scheme.Modules.geomFibreH0Finrank f'
        ((Scheme.Modules.pullback g).obj 𝓛 ⊗
          (Scheme.Modules.pullback (X'.act (β j))).obj ((Scheme.Modules.pullback g).obj 𝓛)) k sk =
      Scheme.Modules.geomFibreH0Finrank (pullback.snd f (Spec.map (CommRingCat.ofHom φ)))
        ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom φ)))).obj 𝓛 ⊗
          (Scheme.Modules.pullback (tup β hg X' j)).obj 𝓛) k sk := by
  have hpb : IsPullback (pullbackIsoOf hg).hom f' (pullback.snd f (Spec.map (CommRingCat.ofHom φ)))
      (Spec.map (CommRingCat.ofHom (RingHom.id R'))) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have hcomp : (pullbackIsoOf hg).hom ≫ tup β hg X' j = X'.act (β j) ≫ g := by simp [tup_def]
  let e₁ : (Scheme.Modules.pullback (pullbackIsoOf hg).hom).obj
      ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom φ)))).obj 𝓛) ≅
      (Scheme.Modules.pullback g).obj 𝓛 :=
    (Scheme.Modules.pullbackComp (pullbackIsoOf hg).hom (pullback.fst f (Spec.map (CommRingCat.ofHom φ)))).app 𝓛 ≪≫
      (Scheme.Modules.pullbackCongr (pullbackIsoOf_hom_fst hg)).app 𝓛
  let e₂ : (Scheme.Modules.pullback (pullbackIsoOf hg).hom).obj ((Scheme.Modules.pullback (tup β hg X' j)).obj 𝓛) ≅
      (Scheme.Modules.pullback (X'.act (β j))).obj ((Scheme.Modules.pullback g).obj 𝓛) :=
    (Scheme.Modules.pullbackComp (pullbackIsoOf hg).hom (tup β hg X' j)).app 𝓛 ≪≫
      (Scheme.Modules.pullbackCongr hcomp).app 𝓛 ≪≫
        ((Scheme.Modules.pullbackComp (X'.act (β j)) g).app 𝓛).symm
  let eIso := Scheme.Modules.pullbackTensorObjIso (pullbackIsoOf hg).hom
      ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom φ)))).obj 𝓛)
      ((Scheme.Modules.pullback (tup β hg X' j)).obj 𝓛) ≪≫ tensorIso e₁ e₂
  have := AlgebraicGeometry.Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback (RingHom.id R')
    (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) f' (pullbackIsoOf hg).hom hpb _ _ eIso k sk
  simpa using this

end Model

/-- U1 step helper: a point lands in a finite intersection of preimages iff each composite lands in the piece.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, `B1HAssembly.range_subset_iInf_preimage_iff` (checked against
source). -/
theorem range_subset_iInf_preimage_iff {E H T : Scheme.{0}} {ι : Type} [Fintype ι]
    (p : ι → (E ⟶ H)) (U : ι → H.Opens) (z : T ⟶ E) :
    Set.range z.base ⊆ ((⨅ j, (p j) ⁻¹ᵁ (U j) : E.Opens) : Set E) ↔
      ∀ j, Set.range (z ≫ p j).base ⊆ (U j : Set H) := by
  constructor
  · intro hz j
    rintro _ ⟨x, rfl⟩
    have hx : z.base x ∈ (⨅ j, (p j) ⁻¹ᵁ (U j) : E.Opens) := hz ⟨x, rfl⟩
    have hle : (⨅ j, (p j) ⁻¹ᵁ (U j) : E.Opens) ≤ (p j) ⁻¹ᵁ (U j) := iInf_le _ j
    have := hle hx
    simpa [Scheme.Hom.comp_base] using this
  · intro hz
    rintro _ ⟨x, rfl⟩
    have hmem : ∀ j, z.base x ∈ (p j) ⁻¹ᵁ (U j) := fun j => by
      have := hz j ⟨x, rfl⟩
      simpa [Scheme.Hom.comp_base] using this
    rw [← Finset.inf_univ_eq_iInf]
    show z.base x ∈ ((Finset.univ.inf fun j => (p j) ⁻¹ᵁ (U j) : E.Opens) : Set E)
    rw [TopologicalSpace.Opens.coe_finset_inf, Finset.inf_set_eq_iInter]
    simp only [Set.mem_iInter, Finset.mem_univ, Function.comp_apply]
    exact fun j _ => hmem j

/-- U1 step (Weil actions from the homomorphism scheme): from a scheme `H` over `Spec R` representing group
homomorphisms of base changes of `(f, L)` to `(f, L)`, separated and locally of finite presentation, with closed
quasi-compact pieces of fixed `h⁰(𝓛 ⊗ φ^*𝓛)`, the Weil actions of a ring `O` with a finite `ℤ`-basis `β` on group
pullbacks of `(f, L)` are represented by a separated scheme `E` locally of finite presentation, with closed
quasi-compact pieces of fixed `h⁰(𝓛 ⊗ act(β j)^*𝓛)` for every `j`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm. `CerednikDrinfeld.QM.exists_representsLatticeActions_of_represents_homScheme`
(`Theorems/Thm_CerednikDrinfeld_QM_exists_representsLatticeActions_of_represents_homScheme.lean`; statement checked
against source), adapted from `LatticeAction Λ` (basis of size `2 * 2`, order hypothesis `hΛ`) to `WeilAction O`
(basis of size `r`), and without FLT's binders `hA`, `h𝓛₁`, `h𝓛₂`, which its proof does not use; proof: its
`P2M/Sol` file, with the same replacement and the table scheme `WeilModuliU1Table.exists_tableScheme_fin_of_represents_homScheme`. -/
theorem weilAction_exists_represents_pieces_of_represents_homScheme (O : Type) [CommRing O] {r : ℕ}
    (β : Fin r → O) (hβ : ∀ x : O, ∃! c : Fin r → ℤ, x = ∑ j, c j • β j)
    (R : Type) [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R)) (L : RelativeGroupLaw R f)
    (hc : L.IsCommutative) (𝓛 : A.Modules)
    (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of R))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
        (φ : pullback f s ⟶ A), φ ≫ f = pullback.snd f s ≫ s → SchemeHomOver s πH)
    (hHnat : (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
          (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of R))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (φ : pullback f s ⟶ A) (hφ : φ ≫ f = pullback.snd f s ≫ s),
        (pt S'' s''
            (pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
                (by rw [Category.assoc, hs]; exact pullback.condition) ≫ φ)
            (by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd, Category.assoc, hs])).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s φ hφ).1))
    (hHsurj : (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
        (x : SchemeHomOver s πH),
        ∃ (φ : pullback f s ⟶ A) (hφ : φ ≫ f = pullback.snd f s ≫ s),
          (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (L.mul (t' ≫ s) P Q).1 t' (L.mul (t' ≫ s) P Q).2 ≫ φ =
              (L.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) ∧
          pt S' s φ hφ = x))
    (hHinj : (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
          (φ φ' : pullback f s ⟶ A) (hφ : φ ≫ f = pullback.snd f s ≫ s) (hφ' : φ' ≫ f = pullback.snd f s ≫ s),
        (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (L.mul (t' ≫ s) P Q).1 t' (L.mul (t' ≫ s) P Q).2 ≫ φ =
              (L.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) →
        (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (L.mul (t' ≫ s) P Q).1 t' (L.mul (t' ≫ s) P Q).2 ≫ φ' =
              (L.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ', by rw [Category.assoc, hφ', ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ', by rw [Category.assoc, hφ', ← Category.assoc, pullback.lift_snd]⟩).1) →
        pt S' s φ hφ = pt S' s φ' hφ' → φ = φ'))
    (hHsep : IsSeparated πH) (hHlft : LocallyOfFiniteType πH) (hHlfp : LocallyOfFinitePresentation πH)
    (hHpieces : (∀ e : ℕ, ∃ U : H.Opens, IsClosed (U : Set H) ∧ QuasiCompact (U.ι ≫ πH) ∧
        ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
          (φ : pullback f s ⟶ A) (hφ : φ ≫ f = pullback.snd f s ≫ s),
          (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (L.mul (t' ≫ s) P Q).1 t' (L.mul (t' ≫ s) P Q).2 ≫ φ =
              (L.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) →
          (Set.range (pt S' s φ hφ).1.base ⊆ (U : Set H) ↔
            ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k),
              Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
                ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛 ⊗ (Scheme.Modules.pullback φ).obj 𝓛) k sk = e))) :
    ∃ (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
      (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g : A' ⟶ A), IsGroupPullback φ L L' g →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE),
      RepresentsWeilActions O L E πE cl ∧ IsSeparated πE ∧ LocallyOfFiniteType πE ∧
      LocallyOfFinitePresentation πE ∧
      (∀ e : Fin r → ℕ, ∃ U : E.Opens, IsClosed (U : Set E) ∧ QuasiCompact (U.ι ≫ πE) ∧
        ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
          (L' : RelativeGroupLaw R' f') (g : A' ⟶ A) (hg : IsGroupPullback φ L L' g) (X' : WeilAction O f' L'),
          (Set.range (cl R' φ L' g hg X').1.base ⊆ (U : Set E) ↔
            ∀ (j : Fin r) (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k),
              Scheme.Modules.geomFibreH0Finrank f'
                ((Scheme.Modules.pullback g).obj 𝓛 ⊗
                  (Scheme.Modules.pullback (X'.act (β j))).obj ((Scheme.Modules.pullback g).obj 𝓛)) k sk =
                e j)) := by
  classical
  choose c' hc' using fun jk : Fin r × Fin r => (hβ (β jk.1 * β jk.2)).exists
  obtain ⟨u, hu⟩ := (hβ 1).exists
  let c : Fin r → Fin r → Fin r → ℤ := fun j k => c' (j, k)
  have hcH : ∀ j k : Fin r, β j * β k = ∑ l, c j k l • β l := fun j k => hc' (j, k)
  obtain ⟨E, πE, p, hp, hEsep, hElft, hElfp, hEpc, hTi, hTii⟩ :=
    WeilModuliU1Table.exists_tableScheme_fin_of_represents_homScheme f L hc c u H πH pt hHnat hHsurj hHinj
      hHsep hHlft hHlfp
  have key : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
      (L' : RelativeGroupLaw R' f') (g : A' ⟶ A) (hg : IsGroupPullback φ L L' g) (X' : WeilAction O f' L'),
      ∃ z : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE,
        ∀ j, z.1 ≫ p j = (pt R' (Spec.map (CommRingCat.ofHom φ)) (tup β hg X' j) (tup_over β hg X' j)).1 :=
    fun R' _ φ _ _ L' g hg X' =>
      (hTii R' (Spec.map (CommRingCat.ofHom φ)) (tup β hg X') (tup_over β hg X') (tup_hom β hg X')).mpr
        (tup_table β hg hc hβ c hcH u hu X')
  choose cl hcl using key
  have ptcongr : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
      (χ χ' : pullback f s ⟶ A) (hχ : χ ≫ f = pullback.snd f s ≫ s) (hχ' : χ' ≫ f = pullback.snd f s ≫ s),
      χ = χ' → pt S' s χ hχ = pt S' s χ' hχ' := by
    rintro S' _ s χ χ' hχ hχ' rfl; rfl
  refine ⟨E, πE, cl, ⟨?_, ?_, ?_⟩, hEsep, hElft, hElfp, ?_⟩
  · intro R' _ φ A' f' L' g hg X' R'' _ ψ A'' f'' L'' g'' hg'' X'' h hh hhg hX
    have hs : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) =
        Spec.map (CommRingCat.ofHom (ψ.comp φ)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    let z' : SchemeHomOver (Spec.map (CommRingCat.ofHom (ψ.comp φ))) πE :=
      ⟨Spec.map (CommRingCat.ofHom ψ) ≫ (cl R' φ L' g hg X').1,
        by rw [Category.assoc, (cl R' φ L' g hg X').2, hs]⟩
    suffices hzz : cl R'' (ψ.comp φ) L'' g'' hg'' X'' = z' from congrArg Subtype.val hzz
    apply hTi R'' _ _ z'
    intro j
    rw [hcl]
    show _ = (Spec.map (CommRingCat.ofHom ψ) ≫ (cl R' φ L' g hg X').1) ≫ p j
    rw [Category.assoc, hcl,
      ← hHnat R' R'' ψ (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom (ψ.comp φ))) hs
        (tup β hg X' j) (tup_over β hg X' j)]
    exact congrArg Subtype.val (ptcongr R'' _ _ _ _ _ (baseChange_tup β hg X' ψ hg'' X'' h hh hhg hX _ j).symm)
  · intro R' _ φ A' f' L' g hg spt
    have hx : ∀ j, (spt.1 ≫ p j) ≫ πH = Spec.map (CommRingCat.ofHom φ) := fun j => by
      rw [Category.assoc, hp, spt.2]
    choose χ hχ hW hptχ using fun j => hHsurj R' (Spec.map (CommRingCat.ofHom φ)) ⟨spt.1 ≫ p j, hx j⟩
    have tabW : TableW L hc R' (Spec.map (CommRingCat.ofHom φ)) c u χ hχ :=
      (hTii R' (Spec.map (CommRingCat.ofHom φ)) χ hχ hW).mp ⟨spt, fun j => by rw [hptχ]⟩
    let e : Fin r → SchemeHomOver f' f' := fun j => endOfMap hg (χ j) (hχ j)
    have hΨe : ∀ j, endTransport hg (e j) = ⟨χ j, hχ j⟩ := fun j => endTransport_endOfMap hg _ _
    have hhom : ∀ (j : Fin r) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R')) (P Q : SchemeHomOver t f'),
        pushPt (e j).1 (e j).2 (L'.mul t P Q) = L'.mul t (pushPt (e j).1 (e j).2 P) (pushPt (e j).1 (e j).2 Q) :=
      fun j => (isHomW_iff hg (e j) (χ j) (hχ j) (congrArg Subtype.val (hΨe j))).mp (hW j)
    have tabE : TableE L' (isCommutative hg hc) c u (fun j => (e j).1) (fun j => (e j).2) :=
      tableE_of_tableW hg hc c u e χ hχ hΨe tabW
    obtain ⟨X', hX'⟩ :=
      ((WeilModuliU1Table.weilAction_table_and_existsUnique_of_table O β hβ c hcH u hu f' L'
        (isCommutative hg hc)).2 (fun j => (e j).1) (fun j => (e j).2) hhom tabE).exists
    refine ⟨X', hTi R' _ _ _ fun j => ?_⟩
    have htup : tup β hg X' j = χ j := by
      have h1 : basisActPt β X' j = e j := Subtype.ext (hX' j)
      rw [tup, h1, hΨe]
    rw [hcl, ptcongr R' _ _ _ _ (hχ j) htup, hptχ]
  · intro R' _ φ A' f' L' g hg X₁ X₂ h12
    have htup : ∀ j, tup β hg X₁ j = tup β hg X₂ j := fun j => by
      apply hHinj R' (Spec.map (CommRingCat.ofHom φ)) _ _ (tup_over β hg X₁ j) (tup_over β hg X₂ j)
        (tup_hom β hg X₁ j) (tup_hom β hg X₂ j)
      apply Subtype.ext
      rw [← hcl R' φ L' g hg X₁ j, ← hcl R' φ L' g hg X₂ j, h12]
    have hact : ∀ j, X₁.act (β j) = X₂.act (β j) := fun j =>
      congrArg Subtype.val
        (endTransport_injective hg (P := basisActPt β X₁ j) (Q := basisActPt β X₂ j) (Subtype.ext (htup j)))
    have htab := WeilModuliU1Table.weilAction_table_and_existsUnique_of_table O β hβ c hcH u hu f' L'
      (isCommutative hg hc)
    obtain ⟨i, -, huniq⟩ := htab.2 (fun j => X₁.act (β j)) (fun j => X₁.act_over (β j))
      (fun j => X₁.act_hom (β j)) (htab.1 X₁)
    exact (huniq X₁ fun j => rfl).trans (huniq X₂ fun j => (hact j).symm).symm
  · intro e
    choose U hUc hUqc hUspec using fun j => hHpieces (e j)
    refine ⟨⨅ j, (p j) ⁻¹ᵁ (U j), (hEpc U hUc hUqc).1, (hEpc U hUc hUqc).2, ?_⟩
    intro R' _ φ A' f' L' g hg X'
    rw [range_subset_iInf_preimage_iff]
    refine forall_congr' fun j => ?_
    rw [hcl, hUspec j R' (Spec.map (CommRingCat.ofHom φ)) (tup β hg X' j) (tup_over β hg X' j)
      (tup_hom β hg X' j)]
    refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun sk => ?_
    rw [geomFibreH0Finrank_model_eq β hg X' 𝓛 j k sk]

/-- U1 body: `O`-actions on group pullbacks of an abelian scheme `(f, L)` with a relatively very ample invertible
sheaf `𝓛` are represented by a separated scheme `E` locally of finite presentation over `Spec R`, with closed
quasi-compact pieces of fixed `h⁰(𝓛 ⊗ act(β j)^*𝓛)`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`CerednikDrinfeld.QM.exists_representsLatticeActions_of_closedImmersionBySections_of_topologicalKrullDim`
(`Theorems/Thm_CerednikDrinfeld_QM_exists_representsLatticeActions_of_closedImmersionBySections_of_topologicalKrullDim.lean`;
statement checked against source), adapted from `LatticeAction Λ` (basis of size `2 * 2`, order hypothesis `hΛ`) to
`WeilAction O` (basis of size `r`); proof: its `P2M/Sol` file, with
`weilAction_exists_represents_pieces_of_represents_homScheme` in place of the QM step. -/
theorem weilAction_exists_represents_pieces_aux (O : Type) [CommRing O] {r : ℕ} (β : Fin r → O)
    (hβ : ∀ x : O, ∃! c : Fin r → ℤ, x = ∑ j, c j • β j)
    (R : Type) [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R)) (L : RelativeGroupLaw R f)
    (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (gA : ℕ) (hdim : ∀ x : ↥(Spec (CommRingCat.of R)), topologicalKrullDim ↥(f.base ⁻¹' {x}) = gA)
    (𝓛 : A.Modules) (h𝓛₁ : Scheme.Modules.IsInvertible 𝓛)
    (h𝓛₂ : Scheme.Modules.ClosedImmersionBySections 𝓛 f) :
    ∃ (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
      (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g : A' ⟶ A), IsGroupPullback φ L L' g →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE),
      RepresentsWeilActions O L E πE cl ∧ IsSeparated πE ∧ LocallyOfFiniteType πE ∧
      LocallyOfFinitePresentation πE ∧
      (∀ e : Fin r → ℕ, ∃ U : E.Opens, IsClosed (U : Set E) ∧ QuasiCompact (U.ι ≫ πE) ∧
        ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
          (L' : RelativeGroupLaw R' f') (g : A' ⟶ A) (hg : IsGroupPullback φ L L' g) (X' : WeilAction O f' L'),
          (Set.range (cl R' φ L' g hg X').1.base ⊆ (U : Set E) ↔
            ∀ (j : Fin r) (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k),
              Scheme.Modules.geomFibreH0Finrank f'
                ((Scheme.Modules.pullback g).obj 𝓛 ⊗
                  (Scheme.Modules.pullback (X'.act (β j))).obj ((Scheme.Modules.pullback g).obj 𝓛)) k sk =
                e j)) := by
  classical
  obtain ⟨H, πH, pt, hnat, hsurj, hinj, hsep, hlft, hlfp, -, hpieces⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections
      R f f L L hc hc hA hA 𝓛 h𝓛₁ h𝓛₂ 𝓛 h𝓛₁ h𝓛₂
  refine weilAction_exists_represents_pieces_of_represents_homScheme O β hβ R f L hc 𝓛 H πH pt hnat hsurj hinj
    hsep hlft hlfp ?_
  intro e
  obtain ⟨U, hUc, hUqc, hU⟩ := hpieces (Polynomial.C (e : ℚ) * Polynomial.X ^ gA)
  refine ⟨U, hUc, hUqc, fun S' _ s φ hφ hhom => ?_⟩
  rw [hU S' s φ hφ hhom]
  have hdeg :=
    GoodReductionJacobian.RelativeGroupLaw.geomFibreH0Finrank_tensorPow_eq_pow_mul_of_hom_of_closedImmersionBySections
      R f f L L hc hc hA hA 𝓛 h𝓛₁ h𝓛₂ 𝓛 h𝓛₁ h𝓛₂ gA hdim S' s φ hφ hhom
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun sk => ?_
  constructor
  · rintro ⟨d₀, hd₀⟩
    have hmpos : 0 < max d₀ 1 := lt_of_lt_of_le Nat.one_pos (le_max_right d₀ 1)
    have h1 := hd₀ (max d₀ 1) (le_max_left _ _)
    rw [hdeg k sk (max d₀ 1) hmpos] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul,
      Nat.cast_pow] at h1
    have hm : ((max d₀ 1 : ℕ) : ℚ) ^ gA ≠ 0 := pow_ne_zero _ (Nat.cast_pos.mpr hmpos).ne'
    have h2 := mul_right_cancel₀ hm ((mul_comm _ _).trans h1)
    exact_mod_cast h2
  · intro he
    refine ⟨1, fun d hd => ?_⟩
    rw [hdeg k sk d hd, he]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul,
      Nat.cast_pow]
    ring

end HodgeLean.Foundations.Library.Families.WeilModuliU1Proofs
