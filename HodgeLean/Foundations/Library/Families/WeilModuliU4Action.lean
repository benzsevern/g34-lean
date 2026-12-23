/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_CerednikDrinfeld_QM_exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_CerednikDrinfeld_QM_exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliW2Defs
public import HodgeLean.Ported.FLT.Definitions.Def_JacJ1Iface
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawBaseChange
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_NeronModelEndomorphismExtension
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_existsUnique_extension_hom_of_genericFibre
public import HodgeLean.Ported.FLT.Theorems.Thm_NeronModelInfra_NeronModelPropertyBundle_of_abelianSchemePropertyBundle

@[expose] public section

/-! # U4 (W2b) step: an action of `O` on the generic fibre of an abelian scheme over a DVR extends

It adapts FLT's QM node `CerednikDrinfeld.QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`
(anthropics/fermats-last-theorem at 6e837e75,
`Theorems/…_exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle.lean` l.12 and its `P2M/Sol` file):
over a discrete valuation ring `R` with fraction field `K`, an action by group-law endomorphisms on the generic fibre of
an abelian scheme extends uniquely to the abelian scheme, through FLT's ported
`AbelianSchemePropertyBundle.existsUnique_extension_hom_of_genericFibre` (Néron extension of homomorphisms).

The QM node acts by a lattice `↥Λ` in a quaternion algebra, so `act_one` and `act_mul` carry membership hypotheses.
Here the acting ring is a commutative ring `O` (W2-D's `WeilAction`), and the statement is
`weilAction_exists_extension_of_isDiscreteValuationRing`. The index-generic extension lemma (`extension_main`, FLT's
`RingActionExtension.main`) and the transport through the pullback square (`ofP`, `toP`, `uAct`, …) are FLT's, with
the universe set to `0`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuliU4Action

section Plumbing

variable {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
variable {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- U4 action step: restricting an endomorphism to the generic fibre and pushing back to the base.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_CerednikDrinfeld_QM_exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle.lean`, lemma
`baseChangePointToBase_genericFibreRestrict` (checked against source). -/
theorem baseChangePointToBase_genericFibreRestrict (φ : SchemeHomOver f f) :
    RelativeGroupLaw.baseChangePointToBase (specGenericFibreInclusion R K) (genericFibreRestrict R K f f φ) =
      GoodReductionJacobian.schemeHomOverComp (pullback.fst f (specGenericFibreInclusion R K))
        pullback.condition φ := by
  apply Subtype.ext
  rw [RelativeGroupLaw.baseChangePointToBase_coe, GoodReductionJacobian.schemeHomOverComp_coe]
  exact genericFibreRestrict_coe_comp_fst f f φ

/-- U4 action step: restriction to the generic fibre respects the group law on endomorphisms.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `genericFibreRestrict_mul` (checked against source). -/
theorem genericFibreRestrict_mul (LA : RelativeGroupLaw R f) (φ ψ : SchemeHomOver f f) :
    genericFibreRestrict R K f f (LA.mul f φ ψ) =
      (LA.genericFibre K).mul (RelativeGroupLaw.genericFibreStr K f)
        (genericFibreRestrict R K f f φ) (genericFibreRestrict R K f f ψ) := by
  rw [RelativeGroupLaw.baseChange_mul, baseChangePointToBase_genericFibreRestrict,
    baseChangePointToBase_genericFibreRestrict,
    ← LA.mul_natural f _ (pullback.fst f (specGenericFibreInclusion R K)) pullback.condition φ ψ]
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst,
      GoodReductionJacobian.schemeHomOverComp_coe]
    exact genericFibreRestrict_coe_comp_fst f f _
  · rw [RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_snd]
    exact genericFibreRestrict_coe_comp_snd f f _

/-- U4 action step: composing a point with a product of endomorphisms.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `schemeHomOverComp_mul` (checked against source). -/
theorem schemeHomOverComp_mul (LA : RelativeGroupLaw R f) (φ ψ : SchemeHomOver f f)
    {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver s f) :
    NeronModelInfra.schemeHomOverComp x (LA.mul f φ ψ) =
      LA.mul s (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp x ψ) :=
  LA.mul_natural f s x.1 x.2 φ ψ

end Plumbing

section Extension

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
variable {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- U4 action step: a family of group-law endomorphisms of the generic fibre of an abelian scheme over a DVR extends
uniquely, compatibly with identities, compositions and sums.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the Sol file of
`QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`, lemma `RingActionExtension.main`
(index type generic, checked against source); its input is FLT's Thm.
`GoodReductionJacobian.AbelianSchemePropertyBundle.existsUnique_extension_hom_of_genericFibre` (ported). -/
theorem extension_main (hA : AbelianSchemePropertyBundle R f) (LA : RelativeGroupLaw R f)
    {ι : Type}
    (u : ι → SchemeHomOver (RelativeGroupLaw.genericFibreStr K f) (RelativeGroupLaw.genericFibreStr K f))
    (hu : ∀ (i : ι) {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of K))
        (x y : SchemeHomOver s (RelativeGroupLaw.genericFibreStr K f)),
        NeronModelInfra.schemeHomOverComp ((LA.genericFibre K).mul s x y) (u i) =
          (LA.genericFibre K).mul s (NeronModelInfra.schemeHomOverComp x (u i))
            (NeronModelInfra.schemeHomOverComp y (u i))) :
    ∃ v : ι → SchemeHomOver f f,
      (∀ i, genericFibreRestrict R K f f (v i) = u i) ∧
      (∀ (i : ι) {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s f),
        NeronModelInfra.schemeHomOverComp (LA.mul s x y) (v i) =
          LA.mul s (NeronModelInfra.schemeHomOverComp x (v i)) (NeronModelInfra.schemeHomOverComp y (v i))) ∧
      (∀ (i : ι) (φ : SchemeHomOver f f), genericFibreRestrict R K f f φ = u i → φ = v i) ∧
      (∀ i, u i = schemeHomOverId (RelativeGroupLaw.genericFibreStr K f) → v i = schemeHomOverId f) ∧
      (∀ i j k, u k = NeronModelInfra.schemeHomOverComp (u i) (u j) →
        v k = NeronModelInfra.schemeHomOverComp (v i) (v j)) ∧
      (∀ i j k,
        (∀ {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of K))
            (x : SchemeHomOver s (RelativeGroupLaw.genericFibreStr K f)),
          NeronModelInfra.schemeHomOverComp x (u k) =
            (LA.genericFibre K).mul s (NeronModelInfra.schemeHomOverComp x (u i))
              (NeronModelInfra.schemeHomOverComp x (u j))) →
        ∀ {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver s f),
          NeronModelInfra.schemeHomOverComp x (v k) =
            LA.mul s (NeronModelInfra.schemeHomOverComp x (v i)) (NeronModelInfra.schemeHomOverComp x (v j))) := by
  have hN : NeronModelPropertyBundle R K f := NeronModelPropertyBundle.of_abelianSchemePropertyBundle R K hA
  have hinj : Function.Injective (genericFibreRestrict R K f f) := hN.endRestrict_bijective.injective
  have : Smooth f := hA.smooth
  have hex : ∀ i, ∃! φ : SchemeHomOver f f,
      genericFibreRestrict R K f f φ = u i ∧
      ∀ {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s f),
        NeronModelInfra.schemeHomOverComp (LA.mul s x y) φ =
          LA.mul s (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ) :=
    fun i => AbelianSchemePropertyBundle.existsUnique_extension_hom_of_genericFibre R K hA LA LA (u i) (hu i)
  choose v hv _huniq using hex
  refine ⟨v, fun i => (hv i).1, fun i S s x y => (hv i).2 s x y, ?_, ?_, ?_, ?_⟩
  · intro i φ hφ
    exact hinj (hφ.trans (hv i).1.symm)
  · intro i hi
    apply hinj
    rw [(hv i).1, hi, genericFibreRestrict_schemeHomOverId]
  · intro i j k hk
    apply hinj
    rw [(hv k).1, hk, genericFibreRestrict_endComp, (hv i).1, (hv j).1]
  · intro i j k hk S s x
    have hvk : v k = LA.mul f (v i) (v j) := by
      apply hinj
      rw [genericFibreRestrict_mul, (hv i).1, (hv j).1, (hv k).1]
      have h := hk (RelativeGroupLaw.genericFibreStr K f) (schemeHomOverId _)
      simpa only [schemeHomOverComp_id_left] using h
    rw [hvk]
    exact schemeHomOverComp_mul LA (v i) (v j) s x

end Extension

section Transport

variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
variable {𝒜 : Scheme.{0}} {f : 𝒜 ⟶ Spec (CommRingCat.of R)}
variable {P : Scheme.{0}} {fP : P ⟶ Spec (CommRingCat.of K)}
variable {g : P ⟶ 𝒜} (hg : IsPullback g fP f (specGenericFibreInclusion R K))

/-- U4 action step: a point of the generic fibre `P` as a point of FLT's generic fibre scheme.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
def `ActionExtension.ofP` (checked against source). -/
def ofP {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of K)} (w : SchemeHomOver t' fP) :
    SchemeHomOver t' (RelativeGroupLaw.genericFibreStr K f) :=
  ⟨w.1 ≫ hg.isoPullback.hom, by
    rw [Category.assoc]
    show w.1 ≫ hg.isoPullback.hom ≫ pullback.snd f (specGenericFibreInclusion R K) = t'
    rw [hg.isoPullback_hom_snd, w.2]⟩

/-- U4 action step: the inverse of `ofP`.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
def `ActionExtension.toP` (checked against source). -/
def toP {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of K)}
    (w : SchemeHomOver t' (RelativeGroupLaw.genericFibreStr K f)) : SchemeHomOver t' fP :=
  ⟨w.1 ≫ hg.isoPullback.inv, by rw [Category.assoc, hg.isoPullback_inv_snd]; exact w.2⟩

/-- U4 action step: the underlying morphism of `ofP`.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.ofP_coe` (checked against source). -/
theorem ofP_coe {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of K)} (w : SchemeHomOver t' fP) :
    (ofP hg w).1 = w.1 ≫ hg.isoPullback.hom := rfl

/-- U4 action step: the underlying morphism of `toP`.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.toP_coe` (checked against source). -/
theorem toP_coe {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of K)}
    (w : SchemeHomOver t' (RelativeGroupLaw.genericFibreStr K f)) :
    (toP hg w).1 = w.1 ≫ hg.isoPullback.inv := rfl

/-- U4 action step: `toP ∘ ofP = id`.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.toP_ofP` (checked against source). -/
theorem toP_ofP {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of K)} (w : SchemeHomOver t' fP) :
    toP hg (ofP hg w) = w := by
  apply Subtype.ext
  rw [toP_coe, ofP_coe, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- U4 action step: `ofP ∘ toP = id`.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.ofP_toP` (checked against source). -/
theorem ofP_toP {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of K)}
    (w : SchemeHomOver t' (RelativeGroupLaw.genericFibreStr K f)) : ofP hg (toP hg w) = w := by
  apply Subtype.ext
  rw [ofP_coe, toP_coe, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- U4 action step: a point of `P` as a point of `𝒜` over the composite base.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
def `ActionExtension.overG` (checked against source). -/
def overG {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of K)} (w : SchemeHomOver t' fP) :
    SchemeHomOver (t' ≫ specGenericFibreInclusion R K) f :=
  ⟨w.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, w.2]⟩

/-- U4 action step: pushing an `ofP` point to the base is `overG`.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.baseChangePointToBase_ofP` (checked against source). -/
theorem baseChangePointToBase_ofP {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of K)}
    (w : SchemeHomOver t' fP) :
    RelativeGroupLaw.baseChangePointToBase (specGenericFibreInclusion R K) (ofP hg w) = overG hg w := by
  apply Subtype.ext
  rw [RelativeGroupLaw.baseChangePointToBase_coe, ofP_coe, Category.assoc, hg.isoPullback_hom_fst]
  rfl

variable (L : RelativeGroupLaw R f) (LP : RelativeGroupLaw K fP)

/-- U4 action step: `g` carries the group law `LP` to `L`.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
def `ActionExtension.SquareHom` (checked against source). -/
def SquareHom : Prop :=
  ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t' fP),
    (LP.mul t' x y).1 ≫ g = (L.mul (t' ≫ specGenericFibreInclusion R K) (overG hg x) (overG hg y)).1

variable {L LP}

/-- U4 action step: `ofP` respects the group laws.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.ofP_mul` (checked against source). -/
theorem ofP_mul (hmul : SquareHom hg L LP) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of K))
    (x y : SchemeHomOver t' fP) :
    ofP hg (LP.mul t' x y) = (L.genericFibre K).mul t' (ofP hg x) (ofP hg y) := by
  apply (RelativeGroupLaw.baseChangePointEquiv (specGenericFibreInclusion R K) t').injective
  show RelativeGroupLaw.baseChangePointToBase _ _ = RelativeGroupLaw.baseChangePointToBase _ _
  rw [RelativeGroupLaw.baseChangePointToBase_mul, baseChangePointToBase_ofP, baseChangePointToBase_ofP,
    baseChangePointToBase_ofP]
  apply Subtype.ext
  exact hmul t' x y

/-- U4 action step: `toP` respects the group laws.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.toP_mul` (checked against source). -/
theorem toP_mul (hmul : SquareHom hg L LP) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of K))
    (x y : SchemeHomOver t' (RelativeGroupLaw.genericFibreStr K f)) :
    toP hg ((L.genericFibre K).mul t' x y) = LP.mul t' (toP hg x) (toP hg y) := by
  have h := ofP_mul hg hmul t' (toP hg x) (toP hg y)
  rw [ofP_toP, ofP_toP] at h
  rw [← h, toP_ofP]

variable {O : Type} [CommRing O]
variable (act : O → (P ⟶ P)) (act_over : ∀ x : O, act x ≫ fP = fP)

/-- U4 action step: an endomorphism of `P` as an endomorphism of FLT's generic fibre scheme.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
def `ActionExtension.uAct` (with `O` in place of `↥Λ`; checked against source). -/
def uAct (x : O) :
    SchemeHomOver (RelativeGroupLaw.genericFibreStr K f) (RelativeGroupLaw.genericFibreStr K f) :=
  ⟨hg.isoPullback.inv ≫ act x ≫ hg.isoPullback.hom, by
    show (hg.isoPullback.inv ≫ act x ≫ hg.isoPullback.hom) ≫ pullback.snd f (specGenericFibreInclusion R K) =
      pullback.snd f (specGenericFibreInclusion R K)
    rw [Category.assoc, Category.assoc, hg.isoPullback_hom_snd, act_over, hg.isoPullback_inv_snd]⟩

omit [CommRing O] in
/-- U4 action step: the underlying morphism of `uAct`.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.uAct_coe` (checked against source). -/
theorem uAct_coe (x : O) :
    (uAct hg act act_over x).1 = hg.isoPullback.inv ≫ act x ≫ hg.isoPullback.hom := rfl

omit [CommRing O] in
/-- U4 action step: composing with `uAct` is `ofP` of the pushed point.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.schemeHomOverComp_uAct` (checked against source). -/
theorem schemeHomOverComp_uAct {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of K)}
    (w : SchemeHomOver t' (RelativeGroupLaw.genericFibreStr K f)) (x : O) :
    NeronModelInfra.schemeHomOverComp w (uAct hg act act_over x) =
      ofP hg (pushPt (act x) (act_over x) (toP hg w)) := by
  apply Subtype.ext
  simp only [NeronModelInfra.schemeHomOverComp_coe, uAct_coe, ofP_coe, mapPt_coe, toP_coe, Category.assoc]

variable {act act_over}

omit [CommRing O] in
/-- U4 action step: `uAct x` respects the group law.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.uAct_hom` (checked against source). -/
theorem uAct_hom (hmul : SquareHom hg L LP)
    (act_hom : ∀ (x : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of K)) (u v : SchemeHomOver t fP),
      pushPt (act x) (act_over x) (LP.mul t u v) =
        LP.mul t (pushPt (act x) (act_over x) u) (pushPt (act x) (act_over x) v))
    (x : O) {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of K))
    (w₁ w₂ : SchemeHomOver s (RelativeGroupLaw.genericFibreStr K f)) :
    NeronModelInfra.schemeHomOverComp ((L.genericFibre K).mul s w₁ w₂) (uAct hg act act_over x) =
      (L.genericFibre K).mul s (NeronModelInfra.schemeHomOverComp w₁ (uAct hg act act_over x))
        (NeronModelInfra.schemeHomOverComp w₂ (uAct hg act act_over x)) := by
  rw [schemeHomOverComp_uAct, schemeHomOverComp_uAct, schemeHomOverComp_uAct, toP_mul hg hmul, act_hom,
    ofP_mul hg hmul]

/-- U4 action step: `uAct` is additive.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.uAct_add` (checked against source). -/
theorem uAct_add (hmul : SquareHom hg L LP)
    (act_add : ∀ (x y : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of K)) (u : SchemeHomOver t fP),
      pushPt (act (x + y)) (act_over (x + y)) u =
        LP.mul t (pushPt (act x) (act_over x) u) (pushPt (act y) (act_over y) u))
    (x y : O) {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of K))
    (w : SchemeHomOver s (RelativeGroupLaw.genericFibreStr K f)) :
    NeronModelInfra.schemeHomOverComp w (uAct hg act act_over (x + y)) =
      (L.genericFibre K).mul s (NeronModelInfra.schemeHomOverComp w (uAct hg act act_over x))
        (NeronModelInfra.schemeHomOverComp w (uAct hg act act_over y)) := by
  rw [schemeHomOverComp_uAct, schemeHomOverComp_uAct, schemeHomOverComp_uAct, act_add, ofP_mul hg hmul]

/-- U4 action step: `uAct 1` is the identity.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.uAct_one` (without the membership hypothesis; checked against source). -/
theorem uAct_one (act_one : act 1 = 𝟙 P) :
    uAct hg act act_over 1 = schemeHomOverId (RelativeGroupLaw.genericFibreStr K f) := by
  apply Subtype.ext
  rw [uAct_coe, act_one, Category.id_comp, Iso.inv_hom_id, schemeHomOverId_coe]

/-- U4 action step: `uAct` is multiplicative.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.uAct_mul` (without the membership hypothesis; checked against source). -/
theorem uAct_mul (act_mul : ∀ x y : O, act (x * y) = act y ≫ act x) (x y : O) :
    uAct hg act act_over (x * y) =
      NeronModelInfra.schemeHomOverComp (uAct hg act act_over y) (uAct hg act act_over x) := by
  apply Subtype.ext
  simp only [uAct_coe, NeronModelInfra.schemeHomOverComp_coe, act_mul x y, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- U4 action step: `pushPt` along an endomorphism over the base is composition.
Source: FLT at 6e837e75, the Sol file of `QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`,
its lemma `ActionExtension.pushPt_eq_schemeHomOverComp` (checked against source). -/
theorem pushPt_eq_schemeHomOverComp {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of R)}
    (φ : SchemeHomOver f f) (w : SchemeHomOver t f) :
    pushPt φ.1 φ.2 w = NeronModelInfra.schemeHomOverComp w φ := rfl

end Transport

/-- U4 step (the adapted QM node): over a discrete valuation ring `R` with fraction field `K`, an action of the
commutative ring `O` by group-law endomorphisms on the generic fibre `P` of an abelian scheme `𝒜` extends to an action
on `𝒜`, compatible with the pullback square and unique among endomorphisms over the base.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`CerednikDrinfeld.QM.exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle`
(`Theorems/Thm_CerednikDrinfeld_QM_exists_action_comp_eq_comp_of_isPullback_of_abelianSchemePropertyBundle.lean` l.12;
statement checked against source), its Sol lemma `ActionExtension.fec_main`, adapted from a quaternion lattice `↥Λ` to a
commutative ring `O` (`act_one`, `act_mul` without membership hypotheses), with the universe set to `0`. -/
theorem weilAction_exists_extension_of_isDiscreteValuationRing {O : Type} [CommRing O]
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {𝒜 : Scheme.{0}} {f : 𝒜 ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (h𝒜 : AbelianSchemePropertyBundle R f)
    {P : Scheme.{0}} {fP : P ⟶ Spec (CommRingCat.of K)} (LP : RelativeGroupLaw K fP)
    (g : P ⟶ 𝒜) (hg : CategoryTheory.IsPullback g fP f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (hg_mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t' fP),
      (LP.mul t' x y).1 ≫ g =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
          ⟨x.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩).1)
    (act : O → (P ⟶ P)) (act_over : ∀ x : O, act x ≫ fP = fP)
    (act_hom : ∀ (x : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of K)) (u v : SchemeHomOver t fP),
      pushPt (act x) (act_over x) (LP.mul t u v) =
        LP.mul t (pushPt (act x) (act_over x) u) (pushPt (act x) (act_over x) v))
    (act_one : act 1 = 𝟙 P)
    (act_mul : ∀ x y : O, act (x * y) = act y ≫ act x)
    (act_add : ∀ (x y : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of K)) (u : SchemeHomOver t fP),
      pushPt (act (x + y)) (act_over (x + y)) u =
        LP.mul t (pushPt (act x) (act_over x) u) (pushPt (act y) (act_over y) u)) :
    ∃ (act' : O → (𝒜 ⟶ 𝒜)) (act'_over : ∀ x : O, act' x ≫ f = f),
      (∀ x : O, act x ≫ g = g ≫ act' x) ∧
      (∀ (x : O) (ψ : 𝒜 ⟶ 𝒜), ψ ≫ f = f → act x ≫ g = g ≫ ψ → ψ = act' x) ∧
      (∀ (x : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (u v : SchemeHomOver t f),
        pushPt (act' x) (act'_over x) (L.mul t u v) =
          L.mul t (pushPt (act' x) (act'_over x) u) (pushPt (act' x) (act'_over x) v)) ∧
      act' 1 = 𝟙 𝒜 ∧
      (∀ x y : O, act' (x * y) = act' y ≫ act' x) ∧
      (∀ (x y : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (u : SchemeHomOver t f),
        pushPt (act' (x + y)) (act'_over (x + y)) u =
          L.mul t (pushPt (act' x) (act'_over x) u) (pushPt (act' y) (act'_over y) u)) := by
  have hg' : IsPullback g fP f (specGenericFibreInclusion R K) := hg
  have hmul : SquareHom hg' L LP := fun t' x y => hg_mul t' x y
  obtain ⟨v, hv₁, hv₂, hv₃, hv₄, hv₅, hv₆⟩ :=
    extension_main K h𝒜 L (uAct hg' act act_over) (fun x S s w₁ w₂ => uAct_hom hg' hmul act_hom x s w₁ w₂)
  refine ⟨fun x => (v x).1, fun x => (v x).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h1 : pullback.fst f (specGenericFibreInclusion R K) ≫ (v x).1 = hg'.isoPullback.inv ≫ act x ≫ g := by
      rw [← genericFibreRestrict_coe_comp_fst f f (v x), hv₁ x, uAct_coe, Category.assoc, Category.assoc,
        hg'.isoPullback_hom_fst]
    calc act x ≫ g
        = hg'.isoPullback.hom ≫ (hg'.isoPullback.inv ≫ act x ≫ g) := by simp
      _ = hg'.isoPullback.hom ≫ pullback.fst f (specGenericFibreInclusion R K) ≫ (v x).1 := by rw [h1]
      _ = g ≫ (v x).1 := by rw [← Category.assoc, hg'.isoPullback_hom_fst]
  · intro x ψ hψ hcomp
    have hres : genericFibreRestrict R K f f ⟨ψ, hψ⟩ = uAct hg' act act_over x := by
      apply Subtype.ext
      apply pullback.hom_ext
      · rw [genericFibreRestrict_coe_comp_fst, uAct_coe, Category.assoc, Category.assoc, hg'.isoPullback_hom_fst,
          hcomp, ← Category.assoc, hg'.isoPullback_inv_fst]
      · rw [genericFibreRestrict_coe_comp_snd]
        exact ((uAct hg' act act_over x).2).symm
    exact congrArg Subtype.val (hv₃ x ⟨ψ, hψ⟩ hres)
  · intro x T t u w
    rw [pushPt_eq_schemeHomOverComp, pushPt_eq_schemeHomOverComp, pushPt_eq_schemeHomOverComp]
    exact hv₂ x t u w
  · exact congrArg Subtype.val (hv₄ 1 (uAct_one hg' act_one))
  · intro x y
    exact congrArg Subtype.val (hv₅ y x (x * y) (uAct_mul hg' act_mul x y))
  · intro x y T t u
    rw [pushPt_eq_schemeHomOverComp, pushPt_eq_schemeHomOverComp, pushPt_eq_schemeHomOverComp]
    exact hv₆ x y (x + y) (fun s w => uAct_add hg' hmul act_add x y s w) t u

end HodgeLean.Foundations.Library.Families.WeilModuliU4Action

end
