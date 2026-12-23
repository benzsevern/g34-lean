/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_CerednikDrinfeld_QM_LatticeAction_forall_trace_eq_iff_of_isGroupPullback.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_exists_opens_isClosed_range_subset_iff_trace.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU2LSteps
public import HodgeLean.Ported.FLT.Theorems.Thm_CerednikDrinfeld_QM_exists_cover_forall_trace_eq_algebraMap_of_smooth_of_isCommutative

@[expose] public section

/-! # U2 remainder: the chart step (L) of the trace locus, built

`exists_chart_trace_omega_eq` is the text of the former  step `weilAction_exists_chart_trace_omega_eq` (L): every
point of the representing scheme `E` has an affine open chart `Spec S → E` and `t ∈ S` such that the trace of `ω` on
every tangent space at a geometric point of an action, whose classifying map sends the point into the chart through
`σ : S → k`, is `σ t`.

The proof is the chart part of FLT's solution of
`AlgebraicGeometry.PolarisedAbelianScheme.exists_opens_isClosed_range_subset_iff_trace` (anthropics/fermats-last-theorem
at 6e837e75, Apache License 2.0, `P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_exists_opens_isClosed_range_subset_iff_trace.lean`,
sections `B4Proof` and `B3Loc`), with `WeilAction` in place of `LatticeAction` and the one element `ω`:
- the ported FLT cover lemma `CerednikDrinfeld.QM.exists_cover_forall_trace_eq_algebraMap_of_smooth_of_isCommutative`
  for the universal action over an affine chart of `E` (from `cl_surjective`), applied to the one endomorphism
  `act ω`;
- the transport of traces along group pullbacks (`endTrace_iff_of_isGroupPullback`, adapted from the solution of the
  ported FLT node `CerednikDrinfeld.QM.LatticeAction.forall_trace_eq_iff_of_isGroupPullback` to one endomorphism);
- the pullback of a Weil action along a group pullback (`pullbackAction`, FLT's `pullbackAction` for `WeilAction`),
  so that `cl_comp` and `cl_injective` identify the actions at a common geometric point. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU2LChartSteps

/-! ### Points along a group pullback -/

section GroupPullback

variable {R' R'' : Type} [CommRing R'] [CommRing R''] {ψ : R' →+* R''}
  {A' A'' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')} {f'' : A'' ⟶ Spec (CommRingCat.of R'')}
  {L' : RelativeGroupLaw R' f'} {L'' : RelativeGroupLaw R'' f''} {h : A'' ⟶ A'}

/-- The square of a group pullback.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.isPullback` of the solution of
`CerednikDrinfeld.QM.LatticeAction.forall_trace_eq_iff_of_isGroupPullback` (Apache License 2.0; copied). -/
theorem isPullback_of_isGroupPullback (hh : IsGroupPullback ψ L' L'' h) :
    IsPullback h f'' f' (Spec.map (CommRingCat.ofHom ψ)) :=
  hh.elim fun hP _ => hP

/-- A point over `t` as a point over `t'` when `t = t'`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.castPt` (Apache License 2.0; copied). -/
def castPt {S : Type} [CommRing S] {B : Scheme.{0}} {fB : B ⟶ Spec (CommRingCat.of S)} {T : Scheme.{0}}
    {t t' : T ⟶ Spec (CommRingCat.of S)} (e : t = t') (P : SchemeHomOver t fB) : SchemeHomOver t' fB :=
  ⟨P.1, e ▸ P.2⟩

/-- `castPt` commutes with the group law.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.castPt_mul` (Apache License 2.0;
copied). -/
theorem castPt_mul {S : Type} [CommRing S] {B : Scheme.{0}} {fB : B ⟶ Spec (CommRingCat.of S)}
    (G : RelativeGroupLaw S fB) {T : Scheme.{0}} {t t' : T ⟶ Spec (CommRingCat.of S)} (e : t = t')
    (P Q : SchemeHomOver t fB) :
    castPt e (G.mul t P Q) = G.mul t' (castPt e P) (castPt e Q) := by
  subst e
  rfl

/-- The image of a point under a group pullback.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.push` (Apache License 2.0; copied). -/
def push (hh : IsGroupPullback ψ L' L'' h) {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of R'')}
    (P : SchemeHomOver t f'') : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom ψ)) f' :=
  ⟨P.1 ≫ h, by rw [Category.assoc, (isPullback_of_isGroupPullback hh).w, ← Category.assoc, P.2]⟩

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.push_val` (Apache License 2.0;
copied). -/
theorem push_val (hh : IsGroupPullback ψ L' L'' h) {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of R'')}
    (P : SchemeHomOver t f'') : (push hh P).1 = P.1 ≫ h :=
  rfl

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.push_mul` (Apache License 2.0;
copied). -/
theorem push_mul (hh : IsGroupPullback ψ L' L'' h) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R''))
    (P Q : SchemeHomOver t f'') : push hh (L''.mul t P Q) = L'.mul _ (push hh P) (push hh Q) := by
  obtain ⟨hP, hm⟩ := hh
  exact Subtype.ext (hm t P Q)

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.push_injective` (Apache License 2.0;
copied). -/
theorem push_injective (hh : IsGroupPullback ψ L' L'' h) {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of R'')} :
    Function.Injective (push hh (T := T) (t := t)) := fun P Q e =>
  Subtype.ext ((isPullback_of_isGroupPullback hh).hom_ext (congrArg Subtype.val e) (by rw [P.2, Q.2]))

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.push_surjective` (Apache License
2.0; copied). -/
theorem push_surjective (hh : IsGroupPullback ψ L' L'' h) {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of R'')} :
    Function.Surjective (push hh (T := T) (t := t)) := fun Q =>
  ⟨⟨(isPullback_of_isGroupPullback hh).lift Q.1 t (by rw [Q.2]), IsPullback.lift_snd _ _ _ _⟩,
    Subtype.ext (IsPullback.lift_fst _ _ _ _)⟩

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.push_one` (Apache License 2.0;
copied). -/
theorem push_one (hh : IsGroupPullback ψ L' L'' h) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R'')) :
    push hh (L''.one t) = L'.one _ := by
  let _inst : Group (SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom ψ)) f') :=
    L'.pointGroup (t ≫ Spec.map (CommRingCat.ofHom ψ))
  have e : push hh (L''.one t) * push hh (L''.one t) = push hh (L''.one t) := by
    show L'.mul _ (push hh (L''.one t)) (push hh (L''.one t)) = push hh (L''.one t)
    rw [← push_mul, L''.one_mul]
  exact mul_eq_left.mp e

end GroupPullback

/-! ### Tangent bases -/

section TangentLemmas

variable {S : Type} [CommRing S] (k : Type) [Field k]

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.fstHom_comp_algebraMap_comp`
(Apache License 2.0; copied). -/
theorem fstHom_comp_algebraMap_comp (sk : S →+* k) :
    (TrivSqZeroExt.fstHom k k k).toRingHom.comp ((algebraMap k (DualNumber k)).comp sk) = sk :=
  RingHom.ext fun r => by
    change (TrivSqZeroExt.fstHom k k k) (algebraMap k (DualNumber k) (sk r)) = sk r
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.scale_comp_algebraMap_comp`
(Apache License 2.0; copied). -/
theorem scale_comp_algebraMap_comp (c : k) (sk : S →+* k) :
    (TrivSqZeroExt.map (R' := k) (c • (LinearMap.id : k →ₗ[k] k))).toRingHom.comp
        ((algebraMap k (DualNumber k)).comp sk) = (algebraMap k (DualNumber k)).comp sk :=
  RingHom.ext fun r => by
    change (TrivSqZeroExt.map (R' := k) (c • (LinearMap.id : k →ₗ[k] k))) (algebraMap k (DualNumber k) (sk r)) =
      algebraMap k (DualNumber k) (sk r)
    rw [AlgHom.commutes]

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.tangentZero_comp_tangentBase`
(Apache License 2.0; copied). -/
theorem tangentZero_comp_tangentBase (sk : S →+* k) : tangentZero k ≫ tangentBase k sk = geomPoint k sk := by
  simp only [tangentZero, tangentBase, geomPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    fstHom_comp_algebraMap_comp]

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.tangentScale_comp_tangentBase`
(Apache License 2.0; copied). -/
theorem tangentScale_comp_tangentBase (c : k) (sk : S →+* k) :
    tangentScale k c ≫ tangentBase k sk = tangentBase k sk := by
  simp only [tangentScale, tangentBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp, scale_comp_algebraMap_comp]

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.tangentBase_comp_specMap`
(Apache License 2.0; copied). -/
theorem tangentBase_comp_specMap {S' : Type} [CommRing S'] (ψ : S →+* S') (sk : S' →+* k) :
    tangentBase k sk ≫ Spec.map (CommRingCat.ofHom ψ) = tangentBase k (sk.comp ψ) := by
  simp only [tangentBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc]

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `TLocProof.geomPoint_comp_specMap` (Apache
License 2.0; copied). -/
theorem geomPoint_comp_specMap {S' : Type} [CommRing S'] (ψ : S →+* S') (sk : S' →+* k) :
    geomPoint k sk ≫ Spec.map (CommRingCat.ofHom ψ) = geomPoint k (sk.comp ψ) := by
  simp only [geomPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end TangentLemmas

/-! ### The trace of one endomorphism on the tangent spaces at a geometric point -/

/-- The trace of the tangent map of an endomorphism `η` over the base is `c` on every finite-dimensional tangent
space at the geometric point `sk`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `ActTrace` of the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.exists_opens_isClosed_range_subset_iff_trace` (for one endomorphism and a
given value `c`). -/
def EndTrace {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    (η : A ⟶ A) (hη : η ≫ f = f) (k : Type) [Field k] (sk : S →+* k) (c : k) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V] (τ : V → SchemeHomOver (tangentBase k sk) f),
    Function.Injective τ →
    (∀ P : SchemeHomOver (tangentBase k sk) f, P ∈ Set.range τ ↔ IsTangentVector L k sk P) →
    (∀ v w : V, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) →
    (∀ (a : k) (v : V), (τ (a • v)).1 = tangentScale k a ≫ (τ v).1) →
    ∀ Φ : V →ₗ[k] V, (∀ v : V, τ (Φ v) = pushPt η hη (τ v)) → LinearMap.trace k V Φ = c

/-- Traces of intertwined endomorphisms agree along a group pullback. Source: FLT,
anthropics/fermats-last-theorem (2026) at 6e837e75, the solution of
`CerednikDrinfeld.QM.LatticeAction.forall_trace_eq_iff_of_isGroupPullback`
(`P2M/Sol/S_CerednikDrinfeld_QM_LatticeAction_forall_trace_eq_iff_of_isGroupPullback.lean`; ported, Apache
License 2.0; copied, for one endomorphism and a given value in place of the lattice action and the reduced
traces). -/
theorem endTrace_iff_of_isGroupPullback {R' R'' : Type} [CommRing R'] [CommRing R''] {ψ : R' →+* R''}
    {A' A'' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')} {f'' : A'' ⟶ Spec (CommRingCat.of R'')}
    {L' : RelativeGroupLaw R' f'} {L'' : RelativeGroupLaw R'' f''} {h : A'' ⟶ A'}
    (hh : IsGroupPullback ψ L' L'' h) (η' : A' ⟶ A') (hη' : η' ≫ f' = f') (η'' : A'' ⟶ A'')
    (hη'' : η'' ≫ f'' = f'') (hact : η'' ≫ h = h ≫ η') (k : Type) [Field k] (sk : R'' →+* k) (c : k) :
    EndTrace L'' η'' hη'' k sk c ↔ EndTrace L' η' hη' k (sk.comp ψ) c := by
  have hbase : tangentBase k sk ≫ Spec.map (CommRingCat.ofHom ψ) = tangentBase k (sk.comp ψ) :=
    tangentBase_comp_specMap k ψ sk
  have hgeom : geomPoint k sk ≫ Spec.map (CommRingCat.ofHom ψ) = geomPoint k (sk.comp ψ) :=
    geomPoint_comp_specMap k ψ sk
  have hscale : ∀ a : k, tangentScale k a ≫ tangentBase k sk = tangentBase k sk := fun a =>
    tangentScale_comp_tangentBase k a sk
  have one_val_congr : ∀ {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R')} (e : t₁ = t₂),
      (L'.one t₁).1 = (L'.one t₂).1 := by
    intro T t₁ t₂ e
    subst e
    rfl
  let Ph : SchemeHomOver (tangentBase k sk) f'' → SchemeHomOver (tangentBase k (sk.comp ψ)) f' :=
    fun P => castPt hbase (push hh P)
  have Phval : ∀ P, (Ph P).1 = P.1 ≫ h := fun P => rfl
  have Phinj : Function.Injective Ph := fun P Q e =>
    push_injective hh (Subtype.ext (by
      have e1 : (Ph P).1 = (Ph Q).1 := congrArg Subtype.val e
      rw [Phval, Phval] at e1
      exact e1))
  have Phsurj : Function.Surjective Ph := fun Q => by
    obtain ⟨P, hP⟩ := push_surjective hh (castPt hbase.symm Q)
    exact ⟨P, Subtype.ext (by rw [Phval, ← push_val hh P, hP]; rfl)⟩
  have Phmul : ∀ P Q, Ph (L''.mul _ P Q) = L'.mul _ (Ph P) (Ph Q) := fun P Q => by
    show castPt hbase (push hh (L''.mul _ P Q)) =
      L'.mul _ (castPt hbase (push hh P)) (castPt hbase (push hh Q))
    rw [push_mul, castPt_mul]
  have Phtan : ∀ P, IsTangentVector L' k (sk.comp ψ) (Ph P) ↔ IsTangentVector L'' k sk P := by
    intro P
    unfold IsTangentVector
    rw [Phval, ← Category.assoc]
    have h1 : (L'.one (geomPoint k (sk.comp ψ))).1 = (L''.one (geomPoint k sk)).1 ≫ h := by
      have := congrArg Subtype.val (push_one hh (geomPoint k sk))
      rw [push_val] at this
      rw [this]
      exact one_val_congr hgeom.symm
    rw [h1]
    constructor
    · intro e
      apply (isPullback_of_isGroupPullback hh).hom_ext e
      rw [Category.assoc, P.2, (L''.one (geomPoint k sk)).2]
      exact tangentZero_comp_tangentBase k sk
    · intro e
      rw [e]
  have Phpush : ∀ P, Ph (pushPt η'' hη'' P) = pushPt η' hη' (Ph P) :=
    fun P => Subtype.ext (by simp only [Phval, mapPt_coe, Category.assoc, hact])
  have Phscale : ∀ (a : k) (P Q : SchemeHomOver (tangentBase k sk) f''),
      (Ph Q).1 = tangentScale k a ≫ (Ph P).1 ↔ Q.1 = tangentScale k a ≫ P.1 := by
    intro a P Q
    rw [Phval, Phval, ← Category.assoc]
    constructor
    · intro e
      apply (isPullback_of_isGroupPullback hh).hom_ext e
      rw [Category.assoc, P.2, Q.2, hscale]
    · intro e
      rw [e]
  let Phe : SchemeHomOver (tangentBase k sk) f'' ≃ SchemeHomOver (tangentBase k (sk.comp ψ)) f' :=
    Equiv.ofBijective Ph ⟨Phinj, Phsurj⟩
  have PhPhe : ∀ Q, Ph (Phe.symm Q) = Q := fun Q => Phe.apply_symm_apply Q
  have PhePh : ∀ P, Phe.symm (Ph P) = P := fun P => Phe.symm_apply_apply P
  constructor
  · intro H V _ _ _ τ hinj hrange hadd hsmul Φ hΦ
    refine H V (fun v => Phe.symm (τ v)) (fun v w e => hinj (Phe.symm.injective e)) ?_ ?_ ?_ Φ ?_
    · intro P
      rw [← Phtan, ← hrange]
      constructor
      · rintro ⟨v, hv⟩
        refine ⟨v, ?_⟩
        have hv' : Phe.symm (τ v) = P := hv
        rw [← hv', PhPhe]
      · rintro ⟨v, hv⟩
        refine ⟨v, ?_⟩
        show Phe.symm (τ v) = P
        rw [hv, PhePh]
    · intro v w
      show Phe.symm (τ (v + w)) = L''.mul _ (Phe.symm (τ v)) (Phe.symm (τ w))
      apply Phinj
      rw [PhPhe, Phmul, PhPhe, PhPhe, hadd]
    · intro a v
      show (Phe.symm (τ (a • v))).1 = tangentScale k a ≫ (Phe.symm (τ v)).1
      rw [← Phscale a, PhPhe, PhPhe]
      exact hsmul a v
    · intro v
      show Phe.symm (τ (Φ v)) = pushPt _ _ (Phe.symm (τ v))
      apply Phinj
      rw [PhPhe, Phpush, PhPhe, hΦ]
  · intro H V _ _ _ τ hinj hrange hadd hsmul Φ hΦ
    refine H V (fun v => Ph (τ v)) (fun v w e => hinj (Phinj e)) ?_ ?_ ?_ Φ ?_
    · intro Q
      obtain ⟨P, rfl⟩ := Phsurj Q
      rw [Phtan, ← hrange]
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨v, Phinj hv⟩
      · rintro ⟨v, hv⟩
        refine ⟨v, ?_⟩
        show Ph (τ v) = Ph P
        rw [hv]
    · intro v w
      show Ph (τ (v + w)) = L'.mul _ (Ph (τ v)) (Ph (τ w))
      rw [hadd, Phmul]
    · intro a v
      show (Ph (τ (a • v))).1 = tangentScale k a ≫ (Ph (τ v)).1
      rw [Phscale]
      exact hsmul a v
    · intro v
      show Ph (τ (Φ v)) = pushPt _ _ (Ph (τ v))
      rw [hΦ, Phpush]

/-! ### Pullback of a Weil action along a group pullback -/

section Transport

variable {O : Type} [CommRing O] {R' R'' : Type} [CommRing R'] [CommRing R''] {ψ : R' →+* R''}
  {A' A'' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')} {f'' : A'' ⟶ Spec (CommRingCat.of R'')}
  {L' : RelativeGroupLaw R' f'} {L'' : RelativeGroupLaw R'' f''} {h : A'' ⟶ A'}

/-- The lift of an endomorphism over the base along a group pullback.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.liftEnd` of the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.exists_opens_isClosed_range_subset_iff_trace` (Apache License 2.0; copied). -/
def liftEnd (hh : IsGroupPullback ψ L' L'' h) (η : A' ⟶ A') (hη : η ≫ f' = f') : A'' ⟶ A'' :=
  (isPullback_of_isGroupPullback hh).lift (h ≫ η) f'' (by rw [Category.assoc, hη]; exact (isPullback_of_isGroupPullback hh).w)

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.liftEnd_comp` (Apache License 2.0;
copied). -/
@[reassoc]
theorem liftEnd_comp (hh : IsGroupPullback ψ L' L'' h) (η : A' ⟶ A') (hη : η ≫ f' = f') :
    liftEnd hh η hη ≫ h = h ≫ η :=
  IsPullback.lift_fst _ _ _ _

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.liftEnd_over` (Apache License 2.0;
copied). -/
theorem liftEnd_over (hh : IsGroupPullback ψ L' L'' h) (η : A' ⟶ A') (hη : η ≫ f' = f') :
    liftEnd hh η hη ≫ f'' = f'' :=
  IsPullback.lift_snd _ _ _ _

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.push_pushPt_liftEnd` (Apache License
2.0; copied). -/
theorem push_pushPt_liftEnd (hh : IsGroupPullback ψ L' L'' h) (η : A' ⟶ A') (hη : η ≫ f' = f')
    {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of R'')} (P : SchemeHomOver t f'') :
    push hh (pushPt (liftEnd hh η hη) (liftEnd_over hh η hη) P) = pushPt η hη (push hh P) := by
  apply Subtype.ext
  simp only [push_val, mapPt_coe, Category.assoc, liftEnd_comp]

/-- The pullback of a Weil action along a group pullback.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.pullbackAction` (Apache License 2.0;
copied, with the fields of `WeilAction` in place of those of `LatticeAction`). -/
def pullbackAction (hh : IsGroupPullback ψ L' L'' h) (X' : WeilAction O f' L') : WeilAction O f'' L'' where
  act x := liftEnd hh (X'.act x) (X'.act_over x)
  act_over x := liftEnd_over hh _ _
  act_hom x T t P Q := by
    apply push_injective hh
    rw [push_pushPt_liftEnd, push_mul, push_mul, push_pushPt_liftEnd, push_pushPt_liftEnd, X'.act_hom]
  act_one := by
    apply (isPullback_of_isGroupPullback hh).hom_ext
    · rw [liftEnd_comp, X'.act_one, Category.comp_id, Category.id_comp]
    · rw [liftEnd_over, Category.id_comp]
  act_mul x y := by
    apply (isPullback_of_isGroupPullback hh).hom_ext
    · simp only [Category.assoc, liftEnd_comp, liftEnd_comp_assoc, X'.act_mul x y]
    · simp only [Category.assoc, liftEnd_over]
  act_add x y T t P := by
    apply push_injective hh
    rw [push_pushPt_liftEnd, push_mul, push_pushPt_liftEnd, push_pushPt_liftEnd, X'.act_add]

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.pullbackAction_act_comp` (Apache
License 2.0; copied). -/
theorem pullbackAction_act_comp (hh : IsGroupPullback ψ L' L'' h) (X' : WeilAction O f' L') (x : O) :
    (pullbackAction hh X').act x ≫ h = h ≫ X'.act x :=
  liftEnd_comp hh (X'.act x) (X'.act_over x)

end Transport

/-! ### Base changes of a relative group law -/

section Pullbacks

variable {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
  {R' : Type} [CommRing R'] {R'' : Type} [CommRing R'']

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.mul_val_congr` (Apache License 2.0;
copied). -/
theorem mul_val_congr (L : RelativeGroupLaw R f) {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)}
    (e : t₁ = t₂) (P Q : SchemeHomOver t₁ f) :
    (L.mul t₁ P Q).1 = (L.mul t₂ ⟨P.1, e ▸ P.2⟩ ⟨Q.1, e ▸ Q.2⟩).1 := by
  subst e
  rfl

/-- The map between two base changes of `f` along `r'` and `r'' = ψ ∘ r'`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.canMap` (Apache License 2.0; copied). -/
def canMap (f : A ⟶ Spec (CommRingCat.of R)) (r' : R →+* R') (r'' : R →+* R'') (ψ : R' →+* R'')
    (e : ψ.comp r' = r'') :
    pullback f (Spec.map (CommRingCat.ofHom r'')) ⟶ pullback f (Spec.map (CommRingCat.ofHom r')) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ψ))
    (by rw [pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e])

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.canMap_fst` (Apache License 2.0;
copied). -/
theorem canMap_fst (f : A ⟶ Spec (CommRingCat.of R)) (r' : R →+* R') (r'' : R →+* R'') (ψ : R' →+* R'')
    (e : ψ.comp r' = r'') :
    canMap f r' r'' ψ e ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.canMap_snd` (Apache License 2.0;
copied). -/
theorem canMap_snd (f : A ⟶ Spec (CommRingCat.of R)) (r' : R →+* R') (r'' : R →+* R'') (ψ : R' →+* R'')
    (e : ψ.comp r' = r'') :
    canMap f r' r'' ψ e ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ψ) :=
  pullback.lift_snd _ _ _

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.Spec_map_comp_of_comp_eq` (Apache
License 2.0; copied). -/
theorem Spec_map_comp_of_comp_eq (r' : R →+* R') (r'' : R →+* R'') (ψ : R' →+* R'') (e : ψ.comp r' = r'') :
    Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom r') = Spec.map (CommRingCat.ofHom r'') := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, e]

/-- `canMap` is a group pullback.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.isGroupPullback_canMap` (Apache License
2.0; copied). -/
theorem isGroupPullback_canMap (L : RelativeGroupLaw R f) (r' : R →+* R') (r'' : R →+* R'') (ψ : R' →+* R'')
    (e : ψ.comp r' = r'') :
    IsGroupPullback ψ (L.baseChange (Spec.map (CommRingCat.ofHom r')))
      (L.baseChange (Spec.map (CommRingCat.ofHom r''))) (canMap f r' r'' ψ e) := by
  have hsq : IsPullback (canMap f r' r'' ψ e) (pullback.snd f (Spec.map (CommRingCat.ofHom r'')))
      (pullback.snd f (Spec.map (CommRingCat.ofHom r'))) (Spec.map (CommRingCat.ofHom ψ)) := by
    refine IsPullback.of_right ?_ (canMap_snd f r' r'' ψ e)
      (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom r')))
    rw [canMap_fst, Spec_map_comp_of_comp_eq r' r'' ψ e]
    exact IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom r''))
  refine ⟨hsq, fun t P Q => ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, canMap_fst, RelativeGroupLaw.baseChange_mul, RelativeGroupLaw.baseChangePointOfBase_coe,
      pullback.lift_fst, RelativeGroupLaw.baseChange_mul, RelativeGroupLaw.baseChangePointOfBase_coe,
      pullback.lift_fst,
      mul_val_congr L (show t ≫ Spec.map (CommRingCat.ofHom r'') =
        (t ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom r') by
          rw [Category.assoc, Spec_map_comp_of_comp_eq r' r'' ψ e])]
    congr 2 <;> apply Subtype.ext <;>
      simp only [RelativeGroupLaw.baseChangePointToBase_coe, Category.assoc, canMap_fst]
  · rw [Category.assoc, canMap_snd, ← Category.assoc, (RelativeGroupLaw.mul _ t P Q).2,
      (RelativeGroupLaw.mul _ _ _ _).2]

/-- Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.Spec_map_ofHom_id` (Apache License
2.0; copied). -/
theorem Spec_map_ofHom_id : Spec.map (CommRingCat.ofHom (RingHom.id R')) = 𝟙 _ := by
  rw [CommRingCat.ofHom_id]
  exact Spec.map_id _

/-- A group pullback along `φ` is isomorphic to the base change along `φ`, as a group pullback along the identity.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.isGroupPullback_isoPullback` (Apache
License 2.0; copied). -/
theorem isGroupPullback_isoPullback (L : RelativeGroupLaw R f) {φ : R →+* R'} {A' : Scheme.{0}}
    {f' : A' ⟶ Spec (CommRingCat.of R')} {L' : RelativeGroupLaw R' f'} {g : A' ⟶ A}
    (hg : IsGroupPullback φ L L' g) :
    IsGroupPullback (RingHom.id R') (L.baseChange (Spec.map (CommRingCat.ofHom φ))) L'
      (isPullback_of_isGroupPullback hg).isoPullback.hom := by
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id R')) = 𝟙 _ := Spec_map_ofHom_id
  have : IsIso (Spec.map (CommRingCat.ofHom (RingHom.id R'))) := by
    rw [hid]
    infer_instance
  have hsq : IsPullback (isPullback_of_isGroupPullback hg).isoPullback.hom f'
      (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (Spec.map (CommRingCat.ofHom (RingHom.id R'))) :=
    IsPullback.of_horiz_isIso ⟨by rw [hid, Category.comp_id, IsPullback.isoPullback_hom_snd]⟩
  refine ⟨hsq, fun t P Q => ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, IsPullback.isoPullback_hom_fst, RelativeGroupLaw.baseChange_mul,
      RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst]
    have e1 := congrArg Subtype.val (push_mul hg t P Q)
    rw [push_val] at e1
    rw [e1, mul_val_congr L (show t ≫ Spec.map (CommRingCat.ofHom φ) =
        (t ≫ Spec.map (CommRingCat.ofHom (RingHom.id R'))) ≫ Spec.map (CommRingCat.ofHom φ) by
          rw [hid, Category.comp_id])]
    congr 2 <;> apply Subtype.ext <;>
      simp only [RelativeGroupLaw.baseChangePointToBase_coe, Category.assoc, IsPullback.isoPullback_hom_fst,
        push_val]
  · rw [Category.assoc, IsPullback.isoPullback_hom_snd, (L'.mul t P Q).2, (RelativeGroupLaw.mul _ _ _ _).2, hid,
      Category.comp_id]

end Pullbacks

/-! ### Transport of the trace of `ω` between realizations -/

section Chart

variable {g d n : ℕ} {R : Type} [CommRing R]

/-- The classifying map does not depend on the proof of the group pullback property.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.cl_val_congr` (Apache License 2.0;
copied). -/
theorem cl_val_congr (X : PolarisedAbelianScheme g d n R) {E : Scheme.{0}} {πE : E ⟶ Spec (CommRingCat.of R)}
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (R' : Type) [CommRing R'] (r₁ r₂ : R →+* R') (e : r₁ = r₂)
    {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A)
    (hg₁ : IsGroupPullback r₁ X.L L' g') (hg₂ : IsGroupPullback r₂ X.L L' g')
    (X' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L') :
    (cl R' r₁ L' g' hg₁ X').1 = (cl R' r₂ L' g' hg₂ X').1 := by
  subst e
  rfl

/-- An action on the base change along `ψ ∘ r` whose classifying map is `Spec ψ` followed by that of an action on the
base change along `r` is the pullback of the latter.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.eq_pullbackAction_of_cl` (Apache License
2.0; copied). -/
theorem eq_pullbackAction_of_cl (X : PolarisedAbelianScheme g d n R) {E : Scheme.{0}}
    {πE : E ⟶ Spec (CommRingCat.of R)}
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ (-1) (-1)) X.L E πE cl)
    {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (r : R →+* R₀) (ψ : R₀ →+* R₁)
    (Xr : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) (pullback.snd X.f (Spec.map (CommRingCat.ofHom r)))
      (X.L.baseChange (Spec.map (CommRingCat.ofHom r))))
    (Xr' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) (pullback.snd X.f (Spec.map (CommRingCat.ofHom (ψ.comp r))))
      (X.L.baseChange (Spec.map (CommRingCat.ofHom (ψ.comp r)))))
    (h : (cl R₁ (ψ.comp r) _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X (ψ.comp r)) Xr').1 =
      Spec.map (CommRingCat.ofHom ψ) ≫ (cl R₀ r _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X r) Xr).1) :
    Xr' = pullbackAction (isGroupPullback_canMap X.L r (ψ.comp r) ψ rfl) Xr := by
  apply hE.cl_injective R₁ (ψ.comp r) _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X (ψ.comp r))
  apply Subtype.ext
  rw [h]
  exact (hE.cl_comp R₀ r _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X r) Xr R₁ ψ _ _
    (WeilModuliU2LSteps.isGroupPullback_baseChange X (ψ.comp r)) (pullbackAction _ Xr)
    (canMap X.f r (ψ.comp r) ψ rfl) (isGroupPullback_canMap X.L _ _ _ _) (canMap_fst _ _ _ _ _)
    (fun x => pullbackAction_act_comp _ _ x)).symm

/-- Transport of `EndTrace` of `act x` between actions on base changes related by their classifying maps.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B3Loc.actTrace_transport` (Apache License 2.0;
copied, for one element `x`). -/
theorem endTrace_transport (X : PolarisedAbelianScheme g d n R) {E : Scheme.{0}} {πE : E ⟶ Spec (CommRingCat.of R)}
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ (-1) (-1)) X.L E πE cl)
    {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (r : R →+* R₀) (r' : R →+* R₁) (ψ : R₀ →+* R₁)
    (e : ψ.comp r = r')
    (Xr : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) (pullback.snd X.f (Spec.map (CommRingCat.ofHom r)))
      (X.L.baseChange (Spec.map (CommRingCat.ofHom r))))
    (Xr' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) (pullback.snd X.f (Spec.map (CommRingCat.ofHom r')))
      (X.L.baseChange (Spec.map (CommRingCat.ofHom r'))))
    (h : (cl R₁ r' _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X r') Xr').1 =
      Spec.map (CommRingCat.ofHom ψ) ≫ (cl R₀ r _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X r) Xr).1)
    (x : QuadraticAlgebra ℤ (-1) (-1)) (k : Type) [Field k] (sk : R₁ →+* k) (c : k) :
    EndTrace (X.L.baseChange (Spec.map (CommRingCat.ofHom r'))) (Xr'.act x) (Xr'.act_over x) k sk c ↔
      EndTrace (X.L.baseChange (Spec.map (CommRingCat.ofHom r))) (Xr.act x) (Xr.act_over x) k (sk.comp ψ) c := by
  subst e
  have hX := eq_pullbackAction_of_cl X cl hE r ψ Xr Xr' h
  subst hX
  exact endTrace_iff_of_isGroupPullback (isGroupPullback_canMap X.L r (ψ.comp r) ψ rfl) (Xr.act x) (Xr.act_over x)
    _ _ (pullbackAction_act_comp _ Xr x) k sk c

/-- `EndTrace` of `act x` for an action on a group pullback along `r` equals that of any action on the base change
along `r` with the same classifying map.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B3Loc.actTrace_iff_of_cl_eq` (Apache License 2.0;
copied, for one element `x`). -/
theorem endTrace_iff_of_cl_eq (X : PolarisedAbelianScheme g d n R) {E : Scheme.{0}}
    {πE : E ⟶ Spec (CommRingCat.of R)}
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ (-1) (-1)) X.L E πE cl)
    {R' : Type} [CommRing R'] (r : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
    (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback r X.L L' g')
    (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L')
    (Xr : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) (pullback.snd X.f (Spec.map (CommRingCat.ofHom r)))
      (X.L.baseChange (Spec.map (CommRingCat.ofHom r))))
    (h : (cl R' r _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X r) Xr).1 = (cl R' r L' g' hg i').1)
    (x : QuadraticAlgebra ℤ (-1) (-1)) (k : Type) [Field k] (sk : R' →+* k) (c : k) :
    EndTrace L' (i'.act x) (i'.act_over x) k sk c ↔
      EndTrace (X.L.baseChange (Spec.map (CommRingCat.ofHom r))) (Xr.act x) (Xr.act_over x) k sk c := by
  have hh := isGroupPullback_isoPullback X.L hg
  have hgid : IsGroupPullback ((RingHom.id R').comp r) X.L L' g' := hg
  have hs' : pullbackAction hh Xr = i' := by
    apply hE.cl_injective R' r L' g' hg
    apply Subtype.ext
    have k0 := hE.cl_comp R' r (X.L.baseChange (Spec.map (CommRingCat.ofHom r))) (pullback.fst _ _)
      (WeilModuliU2LSteps.isGroupPullback_baseChange X r) Xr R' (RingHom.id R') L' g' hgid (pullbackAction hh Xr)
      (isPullback_of_isGroupPullback hg).isoPullback.hom hh (IsPullback.isoPullback_hom_fst _)
      (fun x => pullbackAction_act_comp _ _ x)
    rw [Spec_map_ofHom_id, Category.id_comp, h] at k0
    rw [← k0]
    exact cl_val_congr X cl R' _ _ (RingHom.id_comp r).symm _ _ _ _ _
  subst hs'
  have T := endTrace_iff_of_isGroupPullback hh (Xr.act x) (Xr.act_over x) ((pullbackAction hh Xr).act x)
    ((pullbackAction hh Xr).act_over x) (pullbackAction_act_comp hh Xr x) k sk c
  rw [RingHom.comp_id] at T
  exact T

/-- (L) on one affine open chart `s : Spec Rc → E` through a point `e`: a basic open chart `Spec (Rc_c) → E` around
`e` and the trace function `t` of `ω` on it.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B3Loc.exists_chart`, `B3Loc.tcζ_cl_iff` and
`B3Loc.tcζ_chart_iff` of the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.exists_opens_isClosed_range_subset_iff_trace` (Apache License 2.0; adapted to
`WeilAction` and the one element `ω`); ported FLT Thm.
`CerednikDrinfeld.QM.exists_cover_forall_trace_eq_algebraMap_of_smooth_of_isCommutative`. -/
theorem exists_chart_trace_omega_eq_of_chart (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0})
    (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ (-1) (-1)) X.L E πE cl) (e : E)
    {Rc : Type} [CommRing Rc] (s : Spec (CommRingCat.of Rc) ⟶ E) (hs : IsOpenImmersion s) (𝔭 : PrimeSpectrum Rc)
    (h𝔭 : s.base 𝔭 = e) :
    ∃ (S : Type) (_ : CommRing S) (ι : Spec (CommRingCat.of S) ⟶ E) (_ : IsOpenImmersion ι) (t : S),
      e ∈ Set.range ι.base ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L') (k : Type) [Field k] (sk : R' →+* k) (σ : S →+* k),
        Spec.map (CommRingCat.ofHom σ) ≫ ι = Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1 →
        ∀ (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
          (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
          (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
          (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
          (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
          ∀ Φ : V →ₗ[k] V,
            (∀ v : V, τ (Φ v) =
              pushPt (i'.act QuadraticAlgebra.omega) (i'.act_over QuadraticAlgebra.omega) (τ v)) →
            LinearMap.trace k V Φ = σ t := by
  classical
  obtain ⟨ρ, i₀, hi₀⟩ := WeilModuliU2LSteps.exists_weilAction_cl_eq X E πE cl hE s
  have hρ : s ≫ πE = Spec.map (CommRingCat.ofHom ρ) := by
    rw [← hi₀]
    exact (cl Rc ρ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X ρ) i₀).2
  have hsmooth : Smooth (pullback.snd X.f (Spec.map (CommRingCat.ofHom ρ))) := by
    have _inst : Smooth X.f := X.bundle.smooth
    infer_instance
  obtain ⟨N, c, hspan, hloc⟩ :=
    CerednikDrinfeld.QM.exists_cover_forall_trace_eq_algebraMap_of_smooth_of_isCommutative (a := 0) (b := 0)
      (Λ := ⊥) (X.L.baseChange (Spec.map (CommRingCat.ofHom ρ)))
      (RelativeGroupLaw.IsCommutative.baseChange _ X.comm) hsmooth
      (fun _ => i₀.act QuadraticAlgebra.omega) (fun _ => i₀.act_over QuadraticAlgebra.omega)
      (fun _ => i₀.act_hom QuadraticAlgebra.omega)
  obtain ⟨i, hi⟩ : ∃ i, c i ∉ 𝔭.asIdeal := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hle : Ideal.span (Set.range c) ≤ 𝔭.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hall j)
    rw [hspan] at hle
    exact 𝔭.isPrime.ne_top (top_le_iff.mp hle)
  obtain ⟨t, ht⟩ := hloc i (Localization.Away (c i))
  have h𝔭' : 𝔭 ∈ Set.range (PrimeSpectrum.comap (algebraMap Rc (Localization.Away (c i)))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (c i)) (c i)]
    exact hi
  obtain ⟨𝔮, h𝔮⟩ := h𝔭'
  refine ⟨Localization.Away (c i), inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap Rc (Localization.Away (c i)))) ≫ s, inferInstance, t 0, ⟨𝔮, ?_⟩, ?_⟩
  · have h1 : (Spec.map (CommRingCat.ofHom (algebraMap Rc (Localization.Away (c i)))) ≫ s).base 𝔮 =
        s.base (PrimeSpectrum.comap (algebraMap Rc (Localization.Away (c i))) 𝔮) := rfl
    exact h1.trans ((congrArg s.base h𝔮).trans h𝔭)
  intro R' _ φ A' f' L' g' hg i' k _ sk σ hcl V _ _ _ τ hinj hrange hadd hsmul Φ hΦ
  let _inst : Algebra (Localization.Away (c i)) k := σ.toAlgebra
  have H0 : EndTrace (X.L.baseChange (Spec.map (CommRingCat.ofHom ρ))) (i₀.act QuadraticAlgebra.omega)
      (i₀.act_over QuadraticAlgebra.omega) k (σ.comp (algebraMap Rc (Localization.Away (c i)))) (σ (t 0)) :=
    fun V _ _ _ τ hinj hrange hadd hsmul Φ hΦ =>
      ht k (σ.comp (algebraMap Rc (Localization.Away (c i)))) rfl 0 V τ hinj hrange hadd hsmul Φ hΦ
  have hcl' : Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1 =
      Spec.map (CommRingCat.ofHom (σ.comp (algebraMap Rc (Localization.Away (c i))))) ≫ s := by
    rw [← hcl, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have e₀ : (σ.comp (algebraMap Rc (Localization.Away (c i)))).comp ρ = sk.comp φ := by
    have h1 : Spec.map (CommRingCat.ofHom ((σ.comp (algebraMap Rc (Localization.Away (c i)))).comp ρ)) =
        Spec.map (CommRingCat.ofHom (sk.comp φ)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hρ, ← Category.assoc, ← hcl', Category.assoc,
        (cl R' φ L' g' hg i').2, CommRingCat.ofHom_comp, Spec.map_comp]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  have hk : (Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1) ≫ πE =
      Spec.map (CommRingCat.ofHom (sk.comp φ)) := by
    rw [Category.assoc, (cl R' φ L' g' hg i').2, CommRingCat.ofHom_comp, Spec.map_comp]
  obtain ⟨Xk, hXk⟩ := hE.cl_surjective k (sk.comp φ) _ _
    (WeilModuliU2LSteps.isGroupPullback_baseChange X (sk.comp φ)) ⟨_, hk⟩
  obtain ⟨Xφ, hXφ⟩ := hE.cl_surjective R' φ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X φ)
    (cl R' φ L' g' hg i')
  have T1 := endTrace_iff_of_cl_eq X cl hE φ L' g' hg i' Xφ (congrArg Subtype.val hXφ) QuadraticAlgebra.omega k sk
    (σ (t 0))
  have T2 := endTrace_transport X cl hE φ (sk.comp φ) sk rfl Xφ Xk
    (by rw [hXk, hXφ]) QuadraticAlgebra.omega k (RingHom.id k) (σ (t 0))
  have T3 := endTrace_transport X cl hE ρ (sk.comp φ) (σ.comp (algebraMap Rc (Localization.Away (c i)))) e₀ i₀ Xk
    (by rw [hXk, hi₀]; exact hcl') QuadraticAlgebra.omega k (RingHom.id k) (σ (t 0))
  rw [RingHom.id_comp] at T2 T3
  exact (T1.2 (T2.1 (T3.2 H0))) V τ hinj hrange hadd hsmul Φ hΦ

/-- (L) built: every point of `E` has an affine open chart `Spec S → E` and `t ∈ S` such that, for every action whose
classifying map sends a point `sk` of its base into the chart through `σ`, the trace of `ω` on the tangent space at
`sk` is `σ t` (the text of the former  step `WeilModuli.weilAction_exists_chart_trace_omega_eq`).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the chart step of the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.exists_opens_isClosed_range_subset_iff_trace` (Apache License 2.0; adapted
to `WeilAction`); Mathlib `AlgebraicGeometry.Scheme.exists_affine_mem_range_and_range_subset` (checked against
Mathlib source). -/
theorem exists_chart_trace_omega_eq (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0})
    (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ (-1) (-1)) X.L E πE cl) :
    ∀ e : E, ∃ (S : Type) (_ : CommRing S) (ι : Spec (CommRingCat.of S) ⟶ E) (_ : IsOpenImmersion ι) (t : S),
      e ∈ Set.range ι.base ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L') (k : Type) [Field k] (sk : R' →+* k) (σ : S →+* k),
        Spec.map (CommRingCat.ofHom σ) ≫ ι = Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1 →
        ∀ (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
          (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
          (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
          (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
          (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
          ∀ Φ : V →ₗ[k] V,
            (∀ v : V, τ (Φ v) =
              pushPt (i'.act QuadraticAlgebra.omega) (i'.act_over QuadraticAlgebra.omega) (τ v)) →
            LinearMap.trace k V Φ = σ t := by
  intro e
  obtain ⟨Rc, s, hs, ⟨𝔭, h𝔭⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (U := ⊤) (x := e) trivial
  exact exists_chart_trace_omega_eq_of_chart X E πE cl hE e (Rc := Rc) s hs 𝔭 h𝔭

end Chart

end HodgeLean.Foundations.Library.Families.WeilModuliU2LChartSteps

end
