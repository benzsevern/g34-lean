/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_formallyUnramified_of_represents.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Definitions/Def_AlgebraicGeometry_ModulesRigidify.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_formallyUnramified_of_represents.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliW2Defs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesRigidify
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_RosatiCompatible_pullback_of_isPullback
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_IsSymmetric_pullback_of_isPullback
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_LocIsoOnBase_equivalence
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_eq_of_isPullback_of_isPullback_of_three_le_of_locally
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_eq_of_one_comp_eq_one_comp_of_isPullback_of_comp_eq_comp_of_isNilpotent
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

@[expose] public section

/-! # U5 (W2c): base change of Weil structures, and formal unramifiedness of a representing scheme, the bodies

Proofs of `WeilModuli.WeilStructure.exists_isPullback` and `WeilModuli.weilStructure_formallyUnramified_of_represents`
(`WeilModuliU5.lean`). Both adapt FLT's QM nodes (anthropics/fermats-last-theorem at 6e837e75, their `P2M/Sol` files) to
W1's `WeilStructure`:

- `QMStructure.exists_isPullback`: the action is pulled back through the pullback square (`weilAct`), with the same
  group-law, unit, product, additivity and tangent-trace arguments. The QM node pulls back a canonical polarisation
  datum; a Weil structure carries instead Rosati compatibility and symmetry of the given polarisation, which are pulled
  back by FLT's generic `Polarisation.RosatiCompatible.pullback_of_isPullback` and
  `Polarisation.IsSymmetric.pullback_of_isPullback` (ported for this unit) and moved along the isomorphism
  `gA^* X.pol ≅ X'.pol` (`rosatiCompatible_of_iso`, `isSymmetric_of_iso`). The QM level point has no Weil analogue.
- `QMStructure.formallyUnramified_of_represents`: the infinitesimal lifting argument is FLT's (base change to `C` and to
  `C₀ = C/I`, injectivity of the point map over `C₀`, uniqueness of base-change morphisms at level `n ≥ 3`, rigidity of
  endomorphisms modulo a nilpotent ideal). Since a Weil structure is determined by its action (`weilStructure_ext`), the
  QM step through the level point and the basis `β` is not needed; and since `WeilStructure.IsPullback` keeps the
  polarisation only locally on the base, the uniqueness step uses FLT's `…_of_three_le_of_locally`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU5Proofs

/-! ## Polarisation conditions along an isomorphism of line bundles -/

/-- U5 step: an isomorphism of modules gives `LocIsoOnBase` (with the whole base as the open).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback.lean`, lemma `locIsoOnBase_of_iso`
(checked against source). -/
theorem locIsoOnBase_of_iso {R : Type} [CommRing R] {Y : Scheme.{0}} (q : Y ⟶ Spec (CommRingCat.of R))
    {M M' : Y.Modules} (e : M ≅ M') : Polarisation.LocIsoOnBase q M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback (q ⁻¹ᵁ ⊤).ι).mapIso e⟩⟩

/-- U5 step: symmetry of a line bundle (`[-1]^* 𝓛 ≅ 𝓛` locally on the base) moves along an isomorphism.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Def. `Polarisation.IsSymmetric`
(`Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean`) and Thm. `Polarisation.LocIsoOnBase.equivalence`
(statements checked against source). -/
theorem isSymmetric_of_iso {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) {𝓛 𝓛' : A.Modules} (e : 𝓛 ≅ 𝓛') (h : Polarisation.IsSymmetric f L 𝓛) :
    Polarisation.IsSymmetric f L 𝓛' := by
  unfold Polarisation.IsSymmetric at h ⊢
  have heq := Polarisation.LocIsoOnBase.equivalence f
  exact heq.trans (heq.trans
    (locIsoOnBase_of_iso f ((Scheme.Modules.pullback (Polarisation.negMor f L)).mapIso e.symm)) h)
    (locIsoOnBase_of_iso f e)

/-- U5 step: the Mumford bundle of a line bundle depends on it only up to isomorphism.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Def. `Polarisation.mumfordBundle`
(`Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean`) and `Scheme.Modules.dualMapIso`
(`Definitions/Def_AlgebraicGeometry_ModulesRigidify.lean`) (checked against source). -/
theorem mumfordBundle_nonempty_iso {R : Type} [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R))
    (L : RelativeGroupLaw R f) {𝓛 𝓛' : A.Modules} (e : 𝓛 ≅ 𝓛') :
    Nonempty (Polarisation.mumfordBundle f L 𝓛 ≅ Polarisation.mumfordBundle f L 𝓛') :=
  ⟨tensorIso ((Scheme.Modules.pullback (Polarisation.addMor f L)).mapIso e)
    (tensorIso ((Scheme.Modules.pullback (pullback.fst f f)).mapIso (Scheme.Modules.dualMapIso e))
      ((Scheme.Modules.pullback (pullback.snd f f)).mapIso (Scheme.Modules.dualMapIso e)))⟩

/-- U5 step: Rosati compatibility of an action with a line bundle moves along an isomorphism of line bundles.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Def. `Polarisation.RosatiCompatible`
(`Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean`) and Thm. `Polarisation.LocIsoOnBase.equivalence`
(statements checked against source). -/
theorem rosatiCompatible_of_iso {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) {I : Type} (ι : I → (A ⟶ A)) (hι : ∀ b, ι b ≫ f = f) (star : I → I)
    {𝓛 𝓛' : A.Modules} (e : 𝓛 ≅ 𝓛') (h : Polarisation.RosatiCompatible f L 𝓛 ι hι star) :
    Polarisation.RosatiCompatible f L 𝓛' ι hι star := by
  obtain ⟨eM⟩ := mumfordBundle_nonempty_iso f L e
  intro b
  have heq := Polarisation.LocIsoOnBase.equivalence (pullback.fst f f ≫ f)
  exact heq.trans (heq.trans (locIsoOnBase_of_iso _ ((Scheme.Modules.pullback _).mapIso eM.symm)) (h b))
    (locIsoOnBase_of_iso _ ((Scheme.Modules.pullback _).mapIso eM))

/-! ## Base change of the action through a pullback square -/

/-- U5 step: transport of a point along a proof of equality of its base point.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback.lean`, def `castPt` (checked against
source). -/
def castPt {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} {T : Scheme.{0}}
    {s s' : T ⟶ Spec (CommRingCat.of R)} (h : s = s') (P : SchemeHomOver s f) : SchemeHomOver s' f :=
  ⟨P.1, P.2.trans h⟩

/-- U5 step: `castPt` does not change the underlying morphism.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `castPt_coe` (checked against source). -/
theorem castPt_coe {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} {T : Scheme.{0}}
    {s s' : T ⟶ Spec (CommRingCat.of R)} (h : s = s') (P : SchemeHomOver s f) : (castPt h P).1 = P.1 := rfl

/-- U5 step: the group law commutes with `castPt`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `mul_castPt` (checked against source). -/
theorem mul_castPt {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) {T : Scheme.{0}} {s s' : T ⟶ Spec (CommRingCat.of R)} (h : s = s')
    (P Q : SchemeHomOver s f) : L.mul s' (castPt h P) (castPt h Q) = castPt h (L.mul s P Q) := by
  subst h; rfl

section Square

variable {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}
  {S S' : Type} [CommRing S] [CommRing S'] {φ : S →+* S'}
  {X : PolarisedAbelianScheme g d n S} {X' : PolarisedAbelianScheme g d n S'}
  {gA : X'.A ⟶ X.A}

/-- U5 step: a point of `X'` gives a point of `X` through the base-change morphism `gA`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, def `gPt` (checked against source). -/
def gPt (hg : CategoryTheory.IsPullback gA X'.f X.f (Spec.map (CommRingCat.ofHom φ)))
    {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of S')} (P : SchemeHomOver t' X'.f) :
    SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) X.f :=
  ⟨P.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩

/-- U5 step: `gPt` is injective (pullback square).
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `gPt_injective` (checked against
source). -/
theorem gPt_injective (hg : CategoryTheory.IsPullback gA X'.f X.f (Spec.map (CommRingCat.ofHom φ)))
    {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of S')} {P Q : SchemeHomOver t' X'.f}
    (h : gPt hg P = gPt hg Q) : P = Q := by
  apply Subtype.ext
  apply hg.hom_ext
  · exact congrArg Subtype.val h
  · rw [P.2, Q.2]

/-- U5 step: `gA` carries the group law of `X'` to that of `X`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, def `SqHom` (checked against source). -/
def SqHom (hg : CategoryTheory.IsPullback gA X'.f X.f (Spec.map (CommRingCat.ofHom φ))) : Prop :=
  ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' X'.f),
    (X'.L.mul t' x y).1 ≫ gA = (X.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ)) (gPt hg x) (gPt hg y)).1

variable {hg : CategoryTheory.IsPullback gA X'.f X.f (Spec.map (CommRingCat.ofHom φ))}

/-- U5 step: `gPt` is multiplicative.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `SqHom.gPt_mul` (checked against
source). -/
theorem SqHom.gPt_mul (h : SqHom hg) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S'))
    (x y : SchemeHomOver t' X'.f) : gPt hg (X'.L.mul t' x y) = X.L.mul _ (gPt hg x) (gPt hg y) :=
  Subtype.ext (h t' x y)

/-- U5 step: `gPt` sends the unit to the unit.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `SqHom.gPt_one` (checked against
source). -/
theorem SqHom.gPt_one (h : SqHom hg) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) :
    gPt hg (X'.L.one t') = X.L.one _ := by
  let := X.L.pointGroup (t' ≫ Spec.map (CommRingCat.ofHom φ))
  have hmul : gPt hg (X'.L.one t') = X.L.mul _ (gPt hg (X'.L.one t')) (gPt hg (X'.L.one t')) := by
    conv_lhs => rw [← X'.L.one_mul t' (X'.L.one t')]
    exact h.gPt_mul t' _ _
  have key : (gPt hg (X'.L.one t') : SchemeHomOver _ X.f) * gPt hg (X'.L.one t') = gPt hg (X'.L.one t') * 1 := by
    change X.L.mul _ _ _ = X.L.mul _ _ (X.L.one _)
    rw [X.L.mul_one]; exact hmul.symm
  exact mul_left_cancel key

/-- U5 step: the underlying morphism of the unit, after `gA`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `SqHom.one_coe` (checked against
source). -/
theorem SqHom.one_coe (h : SqHom hg) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S'))
    {t : T ⟶ Spec (CommRingCat.of S)} (ht : t' ≫ Spec.map (CommRingCat.ofHom φ) = t) :
    (X'.L.one t').1 ≫ gA = (X.L.one t).1 := by
  subst ht
  exact congrArg Subtype.val (h.gPt_one t')

/-- U5 step: the base-changed action, `act'(x)` the unique endomorphism of `X'.A` over `Spec S'` with
`act'(x) ≫ gA = gA ≫ act(x)`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, def `act'` (adapted from `QMStructure` to
`WeilStructure`; checked against source). -/
def weilAct (hg : CategoryTheory.IsPullback gA X'.f X.f (Spec.map (CommRingCat.ofHom φ)))
    (w : WeilStructure O star sig X) (x : O) : X'.A ⟶ X'.A :=
  hg.lift (gA ≫ w.act x) X'.f (by rw [Category.assoc, w.act_over, hg.w])

/-- U5 step: the base-changed action intertwines with `gA`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `act'_gA` (checked against source). -/
theorem weilAct_gA (w : WeilStructure O star sig X) (x : O) : weilAct hg w x ≫ gA = gA ≫ w.act x :=
  hg.lift_fst _ _ _

/-- U5 step: `weilAct_gA` composed on the right.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `act'_gA_assoc` (checked against
source). -/
theorem weilAct_gA_assoc (w : WeilStructure O star sig X) (x : O) {Z : Scheme.{0}} (k : X.A ⟶ Z) :
    weilAct hg w x ≫ gA ≫ k = gA ≫ w.act x ≫ k := by
  rw [← Category.assoc, weilAct_gA, Category.assoc]

/-- U5 step: the base-changed action is over the base.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `act'_over` (checked against source). -/
theorem weilAct_over (w : WeilStructure O star sig X) (x : O) : weilAct hg w x ≫ X'.f = X'.f :=
  hg.lift_snd _ _ _

/-- U5 step: `gPt` intertwines the two actions on points.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `gPt_pushPt` (checked against source). -/
theorem gPt_pushPt (w : WeilStructure O star sig X) (x : O) {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of S')}
    (P : SchemeHomOver t' X'.f) :
    gPt hg (pushPt (weilAct hg w x) (weilAct_over w x) P) = pushPt (w.act x) (w.act_over x) (gPt hg P) :=
  Subtype.ext (by
    change (P.1 ≫ weilAct hg w x) ≫ gA = (P.1 ≫ gA) ≫ w.act x
    rw [Category.assoc, weilAct_gA, Category.assoc])

/-- U5 step: the base-changed action respects the group law.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `act'_hom` (checked against source). -/
theorem weilAct_hom (h : SqHom hg) (w : WeilStructure O star sig X) (x : O) {T : Scheme.{0}}
    (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' X'.f) :
    pushPt (weilAct hg w x) (weilAct_over w x) (X'.L.mul t' P Q) =
      X'.L.mul t' (pushPt (weilAct hg w x) (weilAct_over w x) P)
        (pushPt (weilAct hg w x) (weilAct_over w x) Q) := by
  apply gPt_injective hg
  rw [gPt_pushPt, h.gPt_mul, h.gPt_mul, gPt_pushPt, gPt_pushPt]
  exact w.act_hom x _ _ _

/-- U5 step: the base-changed action of `1` is the identity.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `act'_one` (checked against source). -/
theorem weilAct_one (w : WeilStructure O star sig X) : weilAct hg w 1 = 𝟙 X'.A := by
  apply hg.hom_ext
  · rw [weilAct_gA, w.act_one, Category.id_comp, Category.comp_id]
  · rw [weilAct_over, Category.id_comp]

/-- U5 step: the base-changed action is multiplicative (`act (x * y) = act y ≫ act x`).
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `act'_mul` (checked against source). -/
theorem weilAct_mul (w : WeilStructure O star sig X) (x y : O) :
    weilAct hg w (x * y) = weilAct hg w y ≫ weilAct hg w x := by
  apply hg.hom_ext
  · simp only [Category.assoc, weilAct_gA, weilAct_gA_assoc, w.act_mul x y]
  · rw [weilAct_over, Category.assoc, weilAct_over, weilAct_over]

/-- U5 step: the base-changed action is additive on points.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `act'_add` (checked against source). -/
theorem weilAct_add (h : SqHom hg) (w : WeilStructure O star sig X) (x y : O) {T : Scheme.{0}}
    (t' : T ⟶ Spec (CommRingCat.of S')) (P : SchemeHomOver t' X'.f) :
    pushPt (weilAct hg w (x + y)) (weilAct_over w (x + y)) P =
      X'.L.mul t' (pushPt (weilAct hg w x) (weilAct_over w x) P)
        (pushPt (weilAct hg w y) (weilAct_over w y) P) := by
  apply gPt_injective hg
  rw [gPt_pushPt, h.gPt_mul, gPt_pushPt, gPt_pushPt]
  exact w.act_add x y _ _

/-- U5 step: the zero tangent vector over the base point.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `tangentZero_tangentBase` (checked
against source). -/
theorem tangentZero_tangentBase {k : Type} [Field k] (sk : S' →+* k) :
    tangentZero k ≫ tangentBase k sk = geomPoint k sk := by
  have h : (TrivSqZeroExt.fstHom k k k).toRingHom.comp ((algebraMap k (DualNumber k)).comp sk) = sk := by
    ext x
    simp
  unfold tangentZero tangentBase geomPoint
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

/-- U5 step: the tangent base point composed with `Spec φ`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `tangentBase_comp` (checked against
source). -/
theorem tangentBase_comp {k : Type} [Field k] (sk : S' →+* k) :
    tangentBase k sk ≫ Spec.map (CommRingCat.ofHom φ) = tangentBase k (sk.comp φ) := by
  unfold tangentBase
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc]

/-- U5 step: the geometric point composed with `Spec φ`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `geomPoint_comp` (checked against
source). -/
theorem geomPoint_comp {k : Type} [Field k] (sk : S' →+* k) :
    geomPoint k sk ≫ Spec.map (CommRingCat.ofHom φ) = geomPoint k (sk.comp φ) := by
  unfold geomPoint
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

section Trace

variable {k : Type} [Field k] (sk : S' →+* k)
  {V : Type} [AddCommGroup V] [Module k V] (τ : V → SchemeHomOver (tangentBase k sk) X'.f)

/-- U5 step: a tangent frame of `X'` at `sk`, pushed to `X` at `sk ∘ φ` through `gA`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, def `sigma` (checked against source). -/
def tangentPush (v : V) : SchemeHomOver (tangentBase k (sk.comp φ)) X.f :=
  ⟨(τ v).1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, (τ v).2, tangentBase_comp]⟩

omit [AddCommGroup V] [Module k V] in
/-- U5 step: the underlying morphism of `tangentPush`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `sigma_coe` (checked against source). -/
theorem tangentPush_coe (v : V) : (tangentPush (hg := hg) sk τ v).1 = (τ v).1 ≫ gA := rfl

omit [AddCommGroup V] [Module k V] in
/-- U5 step: `tangentPush` is injective when the frame is.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `sigma_injective` (checked against
source). -/
theorem tangentPush_injective (hτinj : Function.Injective τ) :
    Function.Injective (tangentPush (hg := hg) sk τ) := by
  intro v w hvw
  apply hτinj
  apply gPt_injective hg
  apply Subtype.ext
  change (τ v).1 ≫ gA = (τ w).1 ≫ gA
  exact congrArg Subtype.val hvw

omit [AddCommGroup V] [Module k V] in
/-- U5 step: `tangentPush` lands in the tangent vectors.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `sigma_range_of` (checked against
source). -/
theorem tangentPush_range_of (h : SqHom hg)
    (hτrange : ∀ P : SchemeHomOver (tangentBase k sk) X'.f, P ∈ Set.range τ ↔ IsTangentVector X'.L k sk P)
    (v : V) : IsTangentVector X.L k (sk.comp φ) (tangentPush (hg := hg) sk τ v) := by
  have hv : IsTangentVector X'.L k sk (τ v) := (hτrange (τ v)).mp ⟨v, rfl⟩
  unfold IsTangentVector at hv ⊢
  rw [tangentPush_coe, ← Category.assoc, hv]
  exact h.one_coe (geomPoint k sk) (geomPoint_comp sk)

omit [AddCommGroup V] [Module k V] in
/-- U5 step: every tangent vector of `X` at `sk ∘ φ` is in the range of `tangentPush`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `sigma_range_to` (checked against
source). -/
theorem tangentPush_range_to (h : SqHom hg)
    (hτrange : ∀ P : SchemeHomOver (tangentBase k sk) X'.f, P ∈ Set.range τ ↔ IsTangentVector X'.L k sk P)
    (P : SchemeHomOver (tangentBase k (sk.comp φ)) X.f) (hP : IsTangentVector X.L k (sk.comp φ) P) :
    P ∈ Set.range (tangentPush (hg := hg) sk τ) := by
  have hP2 : P.1 ≫ X.f = tangentBase k sk ≫ Spec.map (CommRingCat.ofHom φ) := by rw [P.2, tangentBase_comp]
  let Pt : SchemeHomOver (tangentBase k sk) X'.f := ⟨hg.lift P.1 (tangentBase k sk) hP2, hg.lift_snd _ _ _⟩
  have hPt : Pt.1 ≫ gA = P.1 := hg.lift_fst _ _ _
  have htv : IsTangentVector X'.L k sk Pt := by
    unfold IsTangentVector
    apply hg.hom_ext
    · rw [Category.assoc, hPt]
      unfold IsTangentVector at hP
      rw [hP]
      exact (h.one_coe (geomPoint k sk) (geomPoint_comp sk)).symm
    · rw [Category.assoc, Pt.2, (X'.L.one (geomPoint k sk)).2, tangentZero_tangentBase]
  obtain ⟨v, hv⟩ := (hτrange Pt).mpr htv
  refine ⟨v, Subtype.ext ?_⟩
  rw [tangentPush_coe, hv, hPt]

omit [Module k V] in
/-- U5 step: `tangentPush` is additive.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `sigma_add` (checked against source). -/
theorem tangentPush_add (h : SqHom hg)
    (hτadd : ∀ v w : V, τ (v + w) = X'.L.mul (tangentBase k sk) (τ v) (τ w)) (v w : V) :
    tangentPush (hg := hg) sk τ (v + w) =
      X.L.mul (tangentBase k (sk.comp φ)) (tangentPush (hg := hg) sk τ v) (tangentPush (hg := hg) sk τ w) := by
  apply Subtype.ext
  rw [tangentPush_coe, hτadd, h (tangentBase k sk) (τ v) (τ w)]
  have := congrArg Subtype.val (mul_castPt X.L (tangentBase_comp (φ := φ) sk) (gPt hg (τ v)) (gPt hg (τ w)))
  rw [castPt_coe] at this
  exact this.symm

/-- U5 step: `tangentPush` commutes with the scaling of tangent vectors.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `sigma_smul` (checked against source). -/
theorem tangentPush_smul (hτsmul : ∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) (c : k) (v : V) :
    (tangentPush (hg := hg) sk τ (c • v)).1 = tangentScale k c ≫ (tangentPush (hg := hg) sk τ v).1 := by
  rw [tangentPush_coe, hτsmul, Category.assoc, tangentPush_coe]

/-- U5 step: `tangentPush` intertwines the two actions.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `sigma_act` (checked against source). -/
theorem tangentPush_act (w : WeilStructure O star sig X) (x : O) (Φ : V →ₗ[k] V)
    (hΦ : ∀ v : V, τ (Φ v) = pushPt (weilAct hg w x) (weilAct_over w x) (τ v)) (v : V) :
    tangentPush (hg := hg) sk τ (Φ v) = pushPt (w.act x) (w.act_over x) (tangentPush (hg := hg) sk τ v) := by
  apply Subtype.ext
  rw [tangentPush_coe, hΦ]
  change ((τ v).1 ≫ weilAct hg w x) ≫ gA = ((τ v).1 ≫ gA) ≫ w.act x
  rw [Category.assoc, weilAct_gA, Category.assoc]

/-- U5 step: the tangent trace condition for the base-changed action, from that of `w` at `sk ∘ φ`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback`, lemma `act'_trace` (adapted: the trace
value `sig * m` of W1's `WeilStructure.act_trace` in place of the QM reduced trace; checked against source). -/
theorem weilAct_trace [IsAlgClosed k] [Module.Finite k V] (h : SqHom hg) (w : WeilStructure O star sig X)
    (hτinj : Function.Injective τ)
    (hτrange : ∀ P : SchemeHomOver (tangentBase k sk) X'.f, P ∈ Set.range τ ↔ IsTangentVector X'.L k sk P)
    (hτadd : ∀ v w : V, τ (v + w) = X'.L.mul (tangentBase k sk) (τ v) (τ w))
    (hτsmul : ∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1)
    (x : O) (Φ : V →ₗ[k] V) (hΦ : ∀ v : V, τ (Φ v) = pushPt (weilAct hg w x) (weilAct_over w x) (τ v))
    (m : ℤ) (hm : x + star x = (m : O)) :
    LinearMap.trace k V Φ = ((sig * m : ℤ) : k) :=
  w.act_trace k (sk.comp φ) V (tangentPush (hg := hg) sk τ) (tangentPush_injective sk τ hτinj)
    (fun P => ⟨by rintro ⟨v, rfl⟩; exact tangentPush_range_of sk τ h hτrange v, tangentPush_range_to sk τ h hτrange P⟩)
    (tangentPush_add sk τ h hτadd) (tangentPush_smul sk τ hτsmul) x Φ (tangentPush_act sk τ w x Φ hΦ) m hm

end Trace

/-- U5 step: base change of a Weil structure through a pullback square carrying the group law, with the polarisation
of `X'` isomorphic to the pullback of that of `X`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback.lean`, lemma
`exists_isPullback_of_square` (adapted from `QMStructure` to `WeilStructure`: the fields `rosati` and `symmetric` come
from Thm. `Polarisation.RosatiCompatible.pullback_of_isPullback` and Thm. `Polarisation.IsSymmetric.pullback_of_isPullback`;
checked against source). -/
theorem exists_isPullback_of_square (h : SqHom hg) (w : WeilStructure O star sig X)
    (hgP : ∀ i, (X'.P i).1 ≫ gA = Spec.map (CommRingCat.ofHom φ) ≫ (X.P i).1)
    (hgpol : Nonempty ((Scheme.Modules.pullback gA).obj X.pol ≅ X'.pol)) :
    ∃ w' : WeilStructure O star sig X', WeilStructure.IsPullback φ w w' := by
  obtain ⟨epol⟩ := hgpol
  have hros : Polarisation.RosatiCompatible X'.f X'.L X'.pol (weilAct hg w) (weilAct_over w) star :=
    rosatiCompatible_of_iso X'.L _ _ star epol
      (Polarisation.RosatiCompatible.pullback_of_isPullback S S' φ X.f X.L X'.f X'.L gA hg
        (fun t' x y => h t' x y) w.act w.act_over (weilAct hg w) (weilAct_over w) (weilAct_gA w) star X.pol
        X.pol_isInvertible w.rosati)
  have hsym : Polarisation.IsSymmetric X'.f X'.L X'.pol :=
    isSymmetric_of_iso X'.L epol
      (Polarisation.IsSymmetric.pullback_of_isPullback φ hg X.L X'.L (fun t' x y => h t' x y) X.pol w.symmetric)
  let w' : WeilStructure O star sig X' :=
    { act := weilAct hg w
      act_over := weilAct_over w
      act_hom := fun x _ t' P Q => weilAct_hom h w x t' P Q
      act_one := weilAct_one w
      act_mul := weilAct_mul w
      act_add := fun x y _ t' P => weilAct_add h w x y t' P
      act_trace := fun k _ _ sk V _ _ _ τ hτinj hτrange hτadd hτsmul x Φ hΦ m hm =>
        weilAct_trace sk τ h w hτinj hτrange hτadd hτsmul x Φ hΦ m hm
      rosati := hros
      symmetric := hsym }
  exact ⟨w', gA, ⟨hg, fun t' x y => h t' x y, hgP, locIsoOnBase_of_iso X'.f epol⟩, weilAct_gA w⟩

end Square

/-- U5 body of `WeilModuli.WeilStructure.exists_isPullback`: Weil structures have base changes along every base change
of the underlying polarised abelian scheme.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.exists_isPullback`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback.lean`; adapted from `QMStructure`
to `WeilStructure`; checked against source). -/
theorem weilStructure_exists_isPullback_aux {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}
    {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    {X : PolarisedAbelianScheme g d n S} {X' : PolarisedAbelianScheme g d n S'}
    (hX : PolarisedAbelianScheme.IsPullback φ X X') (w : WeilStructure O star sig X) :
    ∃ w' : WeilStructure O star sig X', WeilStructure.IsPullback φ w w' := by
  obtain ⟨gA, hg, hmul, hP, hpol⟩ := hX
  exact exists_isPullback_of_square (gA := gA) (hg := hg) (fun t' x y => hmul t' x y) w hP hpol

/-! ## Formal unramifiedness of a representing scheme -/

/-- U5 step: a Weil structure is determined by its action (the other fields are propositions).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_formallyUnramified_of_represents.lean`, lemma `qm_ext`
(adapted: W1's `WeilStructure` has no level point, so the action alone determines it; checked against source). -/
theorem weilStructure_ext {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ} {S : Type} [CommRing S]
    {X : PolarisedAbelianScheme g d n S} {w₁ w₂ : WeilStructure O star sig X} (hact : w₁.act = w₂.act) : w₁ = w₂ := by
  cases w₁
  cases w₂
  cases hact
  rfl

/-- U5 step: `Spec` of a composite ring map.
Source: FLT at 6e837e75, the Sol file of `QMStructure.formallyUnramified_of_represents`, lemma `spec_map_comp`
(checked against source). -/
theorem spec_map_comp {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S')
    (ψ : S' →+* S'') :
    Spec.map (CommRingCat.ofHom (ψ.comp φ)) = Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

/-- U5 step: the group law value only depends on the underlying morphisms of its arguments.
Source: FLT at 6e837e75, the Sol file of `QMStructure.formallyUnramified_of_represents`, lemma `mul_val_congr` (checked
against source). -/
theorem mul_val_congr {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {T : Scheme.{0}} {u u' : T ⟶ Spec (CommRingCat.of S)} (h : u = u')
    (P Q : SchemeHomOver u f) (P' Q' : SchemeHomOver u' f) (hP : P.1 = P'.1) (hQ : Q.1 = Q'.1) :
    (L.mul u P Q).1 = (L.mul u' P' Q').1 := by
  subst h
  obtain rfl : P = P' := Subtype.ext hP
  obtain rfl : Q = Q' := Subtype.ext hQ
  rfl

/-- U5 step: base changes of polarised abelian schemes compose.
Source: FLT at 6e837e75, the Sol file of `QMStructure.formallyUnramified_of_represents`, lemma `isPullback_comp`
(checked against source). -/
theorem isPullback_comp {g d n : ℕ} {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] {φ : S →+* S'}
    {ψ : S' →+* S''} {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'}
    {u'' : PolarisedAbelianScheme g d n S''}
    (h : PolarisedAbelianScheme.IsPullback φ u u') (h' : PolarisedAbelianScheme.IsPullback ψ u' u'') :
    PolarisedAbelianScheme.IsPullback (ψ.comp φ) u u'' := by
  obtain ⟨gA, hg, hmul, hP, hpol⟩ := h
  obtain ⟨gB, hgB, hmulB, hPB, hpolB⟩ := h'
  have hc := spec_map_comp φ ψ
  have hsq : CategoryTheory.IsPullback (gB ≫ gA) u''.f u.f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) := by
    rw [hc]
    exact hgB.paste_horiz hg
  refine ⟨gB ≫ gA, hsq, ?_, ?_, ?_⟩
  · intro T t'' x y
    have h1 := congrArg (fun k => k ≫ gA) (hmulB t'' x y)
    simp only [Category.assoc] at h1
    rw [h1, hmul]
    exact mul_val_congr u.L (by rw [Category.assoc, hc]) _ _ _ _ (Category.assoc _ _ _) (Category.assoc _ _ _)
  · intro i
    rw [← Category.assoc, hPB, Category.assoc, hP, ← Category.assoc, hc]
  · exact ⟨(Scheme.Modules.pullbackComp gB gA).symm.app u.pol ≪≫
      (Scheme.Modules.pullback gB).mapIso hpol.some ≪≫ hpolB.some⟩

/-- U5 step: an endomorphism respecting the group law fixes the unit section.
Source: FLT at 6e837e75, the Sol file of `QMStructure.formallyUnramified_of_represents`, lemma `one_comp_eq_of_hom`
(checked against source). -/
theorem one_comp_eq_of_hom {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (e : A ⟶ A) (he : e ≫ f = f)
    (hhom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f),
      pushPt e he (L.mul t P Q) = L.mul t (pushPt e he P) (pushPt e he Q)) :
    (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ e = (L.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  let := L.pointGroup (𝟙 (Spec (CommRingCat.of R)))
  have h := hhom (𝟙 _) (L.one _) (L.one _)
  rw [L.one_mul] at h
  have h1 : pushPt e he (L.one (𝟙 _)) = L.one (𝟙 _) :=
    mul_left_cancel (a := pushPt e he (L.one (𝟙 _))) (h.symm.trans (mul_one _).symm)
  exact congrArg Subtype.val h1

/-- U5 step: the kernel of a surjection with square-zero kernel consists of nilpotents.
Source: FLT at 6e837e75, the Sol file of `QMStructure.formallyUnramified_of_represents`, lemma `isNilpotent_of_ker_sq`
(checked against source). -/
theorem isNilpotent_of_ker_sq {C C₀ : Type} [CommRing C] [CommRing C₀] (q : C →+* C₀)
    (hq : RingHom.ker q ^ 2 = ⊥) (c : C) (hc : q c = 0) : IsNilpotent c :=
  ⟨2, by
    have h : c ^ 2 ∈ RingHom.ker q ^ 2 := Ideal.pow_mem_pow (by rwa [RingHom.mem_ker]) 2
    rwa [hq, Ideal.mem_bot] at h⟩

/-- U5 body of `WeilModuli.weilStructure_formallyUnramified_of_represents`: a scheme representing Weil structures on
base changes of `X` (level `n ≥ 3` invertible on the base) is formally unramified over the base.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
Thm. `PolarisedAbelianScheme.QMStructure.formallyUnramified_of_represents`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_formallyUnramified_of_represents.lean`; adapted from
`QMStructure` to `WeilStructure`, with the three representability clauses bundled as `WeilStructure.Represents`, the
local-polarisation uniqueness `PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` in place of
the global one, and `weilStructure_ext` in place of the level-point step; checked against source). -/
theorem weilStructure_formallyUnramified_of_represents_aux (O : Type) [CommRing O] (star : O → O) (sig : ℕ)
    {g d n : ℕ} (hn : 3 ≤ n) (R : Type) [CommRing R] (hn' : IsUnit ((n : ℕ) : R))
    (X : PolarisedAbelianScheme g d n R) (Z : Scheme.{0}) (ζ : Z ⟶ Spec (CommRingCat.of R))
    (ptZ : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T),
      PolarisedAbelianScheme.IsPullback φ X X' → WeilStructure O star sig X' →
        SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ)
    (hrep : WeilStructure.Represents O star sig X ζ ptZ) : FormallyUnramified ζ := by
  refine FormallyUnramified.of_hom_ext ζ fun C C₀ φq hφq hker g₁ g₂ hig hgf => ?_
  obtain ⟨r', hr'⟩ := Spec.map_surjective (g₁ ≫ ζ)
  let r : R →+* ↥C := r'.hom
  have hr : Spec.map (CommRingCat.ofHom r) = g₁ ≫ ζ := by rw [← hr']; rfl
  let z₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom r)) ζ := ⟨g₁, hr.symm⟩
  let z₂ : SchemeHomOver (Spec.map (CommRingCat.ofHom r)) ζ := ⟨g₂, by rw [hr, hgf]⟩
  obtain ⟨XC, hXC⟩ := PolarisedAbelianScheme.exists_isPullback r X
  obtain ⟨w₁, hw₁⟩ := hrep.surj (↥C) r XC hXC z₁
  obtain ⟨w₂, hw₂⟩ := hrep.surj (↥C) r XC hXC z₂
  suffices hw : w₁ = w₂ by
    subst hw
    exact congrArg Subtype.val (hw₁.symm.trans hw₂)
  let p : ↥C →+* ↥C₀ := φq.hom
  have hp : Spec.map (CommRingCat.ofHom p) = Spec.map φq := rfl
  obtain ⟨X₀, hX₀⟩ := PolarisedAbelianScheme.exists_isPullback p XC
  have hX₀' : PolarisedAbelianScheme.IsPullback (p.comp r) X X₀ := isPullback_comp hXC hX₀
  obtain ⟨w₁', hw₁'⟩ := weilStructure_exists_isPullback_aux p hX₀ w₁
  obtain ⟨w₂', hw₂'⟩ := weilStructure_exists_isPullback_aux p hX₀ w₂
  have h₁ := hrep.nat (↥C) (↥C₀) r (p.comp r) p rfl XC X₀ hXC hX₀' w₁ w₁' hw₁'
  have h₂ := hrep.nat (↥C) (↥C₀) r (p.comp r) p rfl XC X₀ hXC hX₀' w₂ w₂' hw₂'
  rw [hw₁, hp] at h₁
  rw [hw₂, hp] at h₂
  have h12' : w₁' = w₂' :=
    hrep.inj (↥C₀) (p.comp r) X₀ hX₀' w₁' w₂' (Subtype.ext (by
      rw [h₁, h₂]
      exact hig))
  subst h12'
  obtain ⟨c₁, ⟨hc₁, hmul₁, hP₁, hpol₁⟩, hact₁⟩ := hw₁'
  obtain ⟨c₂, ⟨hc₂, hmul₂, hP₂, hpol₂⟩, hact₂⟩ := hw₂'
  have hunit : IsUnit ((n : ℕ) : ↥C₀) := by simpa using hn'.map (p.comp r)
  have hc : c₁ = c₂ :=
    PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally hn p hunit XC X₀ c₁ c₂
      hc₁ hmul₁ hP₁ hpol₁ hc₂ hmul₂ hP₂ hpol₂
  subst hc
  refine weilStructure_ext (funext fun x => ?_)
  have hx : c₁ ≫ w₁.act x = c₁ ≫ w₂.act x := by rw [← hact₁ x, ← hact₂ x]
  exact XC.bundle.eq_of_one_comp_eq_one_comp_of_isPullback_of_comp_eq_comp_of_isNilpotent XC.L
    (w₁.act x) (w₂.act x) (w₁.act_over x) (w₂.act_over x)
    ((one_comp_eq_of_hom XC.L _ _ (w₁.act_hom x)).trans (one_comp_eq_of_hom XC.L _ _ (w₂.act_hom x)).symm)
    p hφq (isNilpotent_of_ker_sq p hker) c₁ hc₁ hx

end HodgeLean.Foundations.Library.Families.WeilModuliU5Proofs

end
