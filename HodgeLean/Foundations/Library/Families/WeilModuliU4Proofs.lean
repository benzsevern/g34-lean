/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_universallyClosed_of_represents_of_finiteType.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_not_mem_finite_faithfullyFlat_symmetric_principalSqrt_away_mul_of_symmetric_principalSqrt_faithfullyFlat_atPrime.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_CerednikDrinfeld_QM_LatticeAction_forall_trace_eq_iff_forall_apply_eq_of_smoothOfRelativeDimension.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_AlgebraicGeometry_Polarisation_IsSymmetric_pullback_of_isPullback.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_Polarisation_LocIsoOnBase_of_pullback_of_isPullback_of_injective.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_universallyClosed_of_represents_of_finiteType.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU4Trace
public import HodgeLean.Foundations.Library.Families.WeilModuliU4Action
public import HodgeLean.Foundations.Library.Families.WeilModuliU5Proofs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_LocIsoOnBase_of_pullback_of_isPullback_of_injective
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_universallyClosed_of_forall_isDiscreteValuationRing_finite_residueField_hasLift
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback

@[expose] public section

/-! # U4 (W2b): Weil structures extend over a DVR, and a scheme representing them is universally closed, the bodies

Proofs of `WeilModuli.weilStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing` and
`WeilModuli.weilStructure_universallyClosed_of_represents` (`WeilModuliU4.lean`). Both adapt FLT's QM
nodes (anthropics/fermats-last-theorem at 6e837e75, their `P2M/Sol` files) to W1's `WeilStructure`:

- `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`: the action extends from the generic fibre by
  the adapted node `WeilModuliU4Action.weilAction_exists_extension_of_isDiscreteValuationRing`; the tangent trace
  condition is moved to the generic geometric points through the pullback square (`trace_of_square`) and from there to
  every geometric point by the adapted node `WeilModuliU4Trace.weilTrace_eq_of_forall_injective`. The QM node then
  extends the level point by the valuative criterion and the canonical polarisation datum by a QM-specific node; a Weil
  structure has neither, and carries instead Rosati compatibility, which extends by FLT's generic
  `RelativeGroupLaw.rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing` (ported), and symmetry of
  the polarisation, which descends along the injective `𝒪 → K` by FLT's generic
  `Polarisation.LocIsoOnBase.of_pullback_of_isPullback_of_injective` (ported; step `isSymmetric_of_isPullback_of_injective`).
- `QMStructure.universallyClosed_of_represents_of_finiteType`: FLT's DVR criterion with finite residue fields
  (`universallyClosed_of_forall_isDiscreteValuationRing_finite_residueField_hasLift`, ported): a `K`-point of the
  representing scheme over an `𝒪`-point of the base is a Weil structure on the base change to `K`, which extends to
  `𝒪`; its point over `𝒪` is the lift. Same argument as FLT, with `WeilStructure.Represents` in place of the three
  unbundled clauses. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU4Proofs

/-! ## Points through a pullback square -/

section Transport

variable {K Ω : Type} [CommRing K] [CommRing Ω] (ι : K →+* Ω)
  {A : Scheme.{0}} {fA : A ⟶ Spec (CommRingCat.of Ω)} (LA : RelativeGroupLaw Ω fA)
  {A₀ : Scheme.{0}} {f₀ : A₀ ⟶ Spec (CommRingCat.of K)} (L₀ : RelativeGroupLaw K f₀)
  (g : A ⟶ A₀) (hg : IsPullback g fA f₀ (Spec.map (CommRingCat.ofHom ι)))

/-- U4 step: transport of a point along an equality of base points.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing.lean`,
def `QMValExtDVR.rebase` (checked against source). -/
def rebase (f : A₀ ⟶ Spec (CommRingCat.of K)) {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of K)} (h : t₁ = t₂)
    (P : SchemeHomOver t₁ f) : SchemeHomOver t₂ f := ⟨P.1, P.2.trans h⟩

/-- U4 step: the group law commutes with `rebase`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.rebase_mul` (checked against source). -/
theorem rebase_mul {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of K)} (h : t₁ = t₂)
    (P Q : SchemeHomOver t₁ f₀) : rebase f₀ h (L₀.mul t₁ P Q) = L₀.mul t₂ (rebase f₀ h P) (rebase f₀ h Q) := by
  subst h; rfl

/-- U4 step: a point of `A` gives a point of `A₀` through the square.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, def
`QMValExtDVR.push` (checked against source). -/
def pushSq {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of Ω)} {t₀ : T ⟶ Spec (CommRingCat.of K)}
    (ht : t' ≫ Spec.map (CommRingCat.ofHom ι) = t₀) (Q : SchemeHomOver t' fA) : SchemeHomOver t₀ f₀ :=
  ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2, ht]⟩

/-- U4 step: the underlying morphism of `pushSq`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.push_coe` (checked against source). -/
theorem pushSq_coe {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of Ω)} {t₀ : T ⟶ Spec (CommRingCat.of K)}
    (ht : t' ≫ Spec.map (CommRingCat.ofHom ι) = t₀) (Q : SchemeHomOver t' fA) :
    (pushSq ι g hg ht Q).1 = Q.1 ≫ g := rfl

/-- U4 step: a point of `A₀` lifts to `A` through the square.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, def
`QMValExtDVR.lift` (checked against source). -/
def liftSq {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of Ω)} {t₀ : T ⟶ Spec (CommRingCat.of K)}
    (ht : t' ≫ Spec.map (CommRingCat.ofHom ι) = t₀) (P : SchemeHomOver t₀ f₀) : SchemeHomOver t' fA :=
  ⟨hg.lift P.1 t' (by rw [P.2, ht]), hg.lift_snd _ _ _⟩

/-- U4 step: `liftSq` followed by `g` is the original point.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.lift_coe_g` (checked against source). -/
theorem liftSq_coe_g {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of Ω)} {t₀ : T ⟶ Spec (CommRingCat.of K)}
    (ht : t' ≫ Spec.map (CommRingCat.ofHom ι) = t₀) (P : SchemeHomOver t₀ f₀) :
    (liftSq ι g hg ht P).1 ≫ g = P.1 :=
  hg.lift_fst _ _ _

/-- U4 step: `pushSq ∘ liftSq = id`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.push_lift` (checked against source). -/
theorem pushSq_liftSq {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of Ω)} {t₀ : T ⟶ Spec (CommRingCat.of K)}
    (ht : t' ≫ Spec.map (CommRingCat.ofHom ι) = t₀) (P : SchemeHomOver t₀ f₀) :
    pushSq ι g hg ht (liftSq ι g hg ht P) = P :=
  Subtype.ext (liftSq_coe_g ι g hg ht P)

/-- U4 step: `liftSq ∘ pushSq = id`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.lift_push` (checked against source). -/
theorem liftSq_pushSq {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of Ω)} {t₀ : T ⟶ Spec (CommRingCat.of K)}
    (ht : t' ≫ Spec.map (CommRingCat.ofHom ι) = t₀) (Q : SchemeHomOver t' fA) :
    liftSq ι g hg ht (pushSq ι g hg ht Q) = Q := by
  apply Subtype.ext
  apply hg.hom_ext
  · rw [liftSq_coe_g]; rfl
  · rw [(liftSq ι g hg ht (pushSq ι g hg ht Q)).2, Q.2]

/-- U4 step: `liftSq` is injective.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.lift_injective` (checked against source). -/
theorem liftSq_injective {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of Ω)} {t₀ : T ⟶ Spec (CommRingCat.of K)}
    (ht : t' ≫ Spec.map (CommRingCat.ofHom ι) = t₀) :
    Function.Injective (liftSq ι g hg ht (fA := fA) (f₀ := f₀)) :=
  fun P Q h => by rw [← pushSq_liftSq ι g hg ht P, ← pushSq_liftSq ι g hg ht Q, h]

variable
  (hg_mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of Ω)) (P Q : SchemeHomOver t' fA),
      (LA.mul t' P Q).1 ≫ g =
        (L₀.mul (t' ≫ Spec.map (CommRingCat.ofHom ι))
          ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1)

include hg_mul in
/-- U4 step: `pushSq` respects the group laws.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.push_mul` (checked against source). -/
theorem pushSq_mul {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of Ω)} {t₀ : T ⟶ Spec (CommRingCat.of K)}
    (ht : t' ≫ Spec.map (CommRingCat.ofHom ι) = t₀) (P Q : SchemeHomOver t' fA) :
    pushSq ι g hg ht (LA.mul t' P Q) = L₀.mul t₀ (pushSq ι g hg ht P) (pushSq ι g hg ht Q) := by
  apply Subtype.ext
  change (LA.mul t' P Q).1 ≫ g = _
  rw [hg_mul]
  exact congrArg Subtype.val (rebase_mul L₀ ht _ _)

include hg_mul in
/-- U4 step: `liftSq` respects the group laws.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.lift_mul` (checked against source). -/
theorem liftSq_mul {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of Ω)} {t₀ : T ⟶ Spec (CommRingCat.of K)}
    (ht : t' ≫ Spec.map (CommRingCat.ofHom ι) = t₀) (P Q : SchemeHomOver t₀ f₀) :
    liftSq ι g hg ht (L₀.mul t₀ P Q) = LA.mul t' (liftSq ι g hg ht P) (liftSq ι g hg ht Q) := by
  conv_lhs => rw [← pushSq_liftSq ι g hg ht P, ← pushSq_liftSq ι g hg ht Q]
  rw [← pushSq_mul ι LA L₀ g hg hg_mul ht, liftSq_pushSq]

include hg_mul in
/-- U4 step: `pushSq` carries the unit to the unit.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.push_one` (checked against source). -/
theorem pushSq_one {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of Ω)} {t₀ : T ⟶ Spec (CommRingCat.of K)}
    (ht : t' ≫ Spec.map (CommRingCat.ofHom ι) = t₀) :
    pushSq ι g hg ht (LA.one t') = L₀.one t₀ := by
  have hx : L₀.mul t₀ (pushSq ι g hg ht (LA.one t')) (pushSq ι g hg ht (LA.one t')) =
      pushSq ι g hg ht (LA.one t') := by
    rw [← pushSq_mul ι LA L₀ g hg hg_mul ht, LA.one_mul]
  calc pushSq ι g hg ht (LA.one t')
      = L₀.mul t₀ (L₀.one t₀) (pushSq ι g hg ht (LA.one t')) := (L₀.one_mul _ _).symm
    _ = L₀.mul t₀ (L₀.mul t₀ (L₀.inv t₀ (pushSq ι g hg ht (LA.one t'))) (pushSq ι g hg ht (LA.one t')))
          (pushSq ι g hg ht (LA.one t')) := by rw [L₀.inv_mul_cancel]
    _ = L₀.mul t₀ (L₀.inv t₀ (pushSq ι g hg ht (LA.one t')))
          (L₀.mul t₀ (pushSq ι g hg ht (LA.one t')) (pushSq ι g hg ht (LA.one t'))) := L₀.mul_assoc _ _ _ _
    _ = L₀.mul t₀ (L₀.inv t₀ (pushSq ι g hg ht (LA.one t'))) (pushSq ι g hg ht (LA.one t')) := by rw [hx]
    _ = L₀.one t₀ := L₀.inv_mul_cancel _ _

include hg_mul in
/-- U4 step: the unit of `A` maps to the unit of `A₀`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.one_coe_g` (checked against source). -/
theorem one_coe_g {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of Ω)} {t₀ : T ⟶ Spec (CommRingCat.of K)}
    (ht : t' ≫ Spec.map (CommRingCat.ofHom ι) = t₀) : (LA.one t').1 ≫ g = (L₀.one t₀).1 :=
  congrArg Subtype.val (pushSq_one ι LA L₀ g hg hg_mul ht)

end Transport

/-! ## Geometric and tangent bases along a ring map -/

section Bases

variable {K Ω : Type} [CommRing K] [CommRing Ω] (ι : K →+* Ω)

/-- U4 step: geometric points compose with `Spec ι`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.geomPoint_comp` (checked against source). -/
theorem geomPoint_comp (k : Type) [Field k] (s : Ω →+* k) :
    geomPoint k s ≫ Spec.map (CommRingCat.ofHom ι) = geomPoint k (s.comp ι) := by
  rw [geomPoint, geomPoint, ← Spec.map_comp]; rfl

/-- U4 step: tangent bases compose with `Spec ι`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.tangentBase_comp` (checked against source). -/
theorem tangentBase_comp (k : Type) [Field k] (s : Ω →+* k) :
    tangentBase k s ≫ Spec.map (CommRingCat.ofHom ι) = tangentBase k (s.comp ι) := by
  rw [tangentBase, tangentBase, ← Spec.map_comp]; rfl

/-- U4 step: the zero tangent point over a tangent base is the geometric point.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.tangentZero_tangentBase` (checked against source). -/
theorem tangentZero_tangentBase (k : Type) [Field k] (s : Ω →+* k) :
    tangentZero k ≫ tangentBase k s = geomPoint k s := by
  have h : CommRingCat.ofHom ((algebraMap k (DualNumber k)).comp s) ≫
      CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom = CommRingCat.ofHom s := by
    ext r; rfl
  rw [tangentZero, tangentBase, geomPoint, ← Spec.map_comp, h]

/-- U4 step: scaling the tangent direction fixes the tangent base.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.tangentScale_tangentBase` (checked against source). -/
theorem tangentScale_tangentBase (k : Type) [Field k] (s : Ω →+* k) (c : k) :
    tangentScale k c ≫ tangentBase k s = tangentBase k s := by
  have h : CommRingCat.ofHom ((algebraMap k (DualNumber k)).comp s) ≫
      CommRingCat.ofHom (TrivSqZeroExt.map (R' := k) (c • (LinearMap.id : k →ₗ[k] k))).toRingHom =
      CommRingCat.ofHom ((algebraMap k (DualNumber k)).comp s) := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun r => ?_
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact AlgHom.commutes _ _
  rw [tangentScale, tangentBase, ← Spec.map_comp, h]

end Bases

/-! ## The tangent trace condition through a pullback square -/

section TraceTransport

/-- U4 step: the Weil trace condition at the geometric points of the base `S` that factor through `φ : S →+* S'`
follows from the condition on the base change along `φ`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`, lemma
`QMValExtDVR.trace_of_square` (checked against source), adapted from a quaternion lattice `↥Λ` with value `n` when
`m + star m = n` to a commutative ring `O` with value `sig * n` when `m + star m = n`. -/
theorem trace_of_square {O : Type} [CommRing O] (star : O → O) (sig : ℕ)
    {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of S')} (L' : RelativeGroupLaw S' f')
    (act' : O → (A' ⟶ A')) (act'_over : ∀ x : O, act' x ≫ f' = f')
    (act'_trace : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k)
      (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
      (τ : V → SchemeHomOver (tangentBase k sk) f'),
      Function.Injective τ →
      (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
      (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
      ∀ (x : O) (Φ : V →ₗ[k] V), (∀ v : V, τ (Φ v) = pushPt (act' x) (act'_over x) (τ v)) →
      ∀ m : ℤ, x + star x = (m : O) → LinearMap.trace k V Φ = ((sig * m : ℤ) : k))
    {𝒜 : Scheme.{0}} {f : 𝒜 ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    (act : O → (𝒜 ⟶ 𝒜)) (act_over : ∀ x : O, act x ≫ f = f)
    (g : A' ⟶ 𝒜) (hg : CategoryTheory.IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (hg_mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' f'),
      (L'.mul t' x y).1 ≫ g =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩).1)
    (hg_act : ∀ x : O, act' x ≫ g = g ≫ act x)
    (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k) (s : S' →+* k) (hs : s.comp φ = sk) :
      ∀ (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
        (τ : V → SchemeHomOver (tangentBase k sk) f),
        Function.Injective τ →
        (∀ P : SchemeHomOver (tangentBase k sk) f, P ∈ Set.range τ ↔ IsTangentVector L k sk P) →
        (∀ v w : V, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) →
        (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
        ∀ (m : O) (Φ : V →ₗ[k] V), (∀ v : V, τ (Φ v) = pushPt (act m) (act_over m) (τ v)) →
        ∀ n : ℤ, m + star m = (n : O) → LinearMap.trace k V Φ = ((sig * n : ℤ) : k) := by
  intro V _ _ _ τ hinj hrange hadd hscale m Φ hΦ n hn
  have htb : tangentBase k s ≫ Spec.map (CommRingCat.ofHom φ) = tangentBase k sk := by
    rw [tangentBase_comp, hs]
  have hgp : geomPoint k s ≫ Spec.map (CommRingCat.ofHom φ) = geomPoint k sk := by
    rw [geomPoint_comp, hs]
  let τ' : V → SchemeHomOver (tangentBase k s) f' := fun v => liftSq φ g hg htb (τ v)
  have hτ'g : ∀ v, (τ' v).1 ≫ g = (τ v).1 := fun v => liftSq_coe_g φ g hg htb (τ v)
  have hone : (L'.one (geomPoint k s)).1 ≫ g = (L.one (geomPoint k sk)).1 :=
    one_coe_g φ L' L g hg hg_mul hgp
  refine act'_trace k s V τ' ?_ ?_ ?_ ?_ m Φ ?_ n hn
  · exact (liftSq_injective φ g hg htb).comp hinj
  · intro P
    constructor
    · rintro ⟨v, rfl⟩
      have hv : IsTangentVector L k sk (τ v) := (hrange (τ v)).mp ⟨v, rfl⟩
      change tangentZero k ≫ (τ' v).1 = (L'.one (geomPoint k s)).1
      apply hg.hom_ext
      · rw [Category.assoc, hτ'g, hone]; exact hv
      · rw [Category.assoc, (τ' v).2, (L'.one (geomPoint k s)).2, tangentZero_tangentBase]
    · intro hP
      have hP' : IsTangentVector L k sk (pushSq φ g hg htb P) := by
        change tangentZero k ≫ (P.1 ≫ g) = (L.one (geomPoint k sk)).1
        rw [← Category.assoc, show tangentZero k ≫ P.1 = _ from hP, hone]
      obtain ⟨v, hv⟩ := (hrange _).mpr hP'
      exact ⟨v, by change liftSq φ g hg htb (τ v) = P; rw [hv, liftSq_pushSq]⟩
  · intro v w
    change liftSq φ g hg htb (τ (v + w)) =
      L'.mul _ (liftSq φ g hg htb (τ v)) (liftSq φ g hg htb (τ w))
    rw [hadd, liftSq_mul φ L' L g hg hg_mul htb]
  · intro c v
    apply hg.hom_ext
    · rw [Category.assoc, hτ'g, hτ'g, hscale]
    · rw [Category.assoc, (τ' (c • v)).2, (τ' v).2, tangentScale_tangentBase]
  · intro v
    apply Subtype.ext
    apply hg.hom_ext
    · change (τ' (Φ v)).1 ≫ g = ((τ' v).1 ≫ act' m) ≫ g
      rw [hτ'g, hΦ, Category.assoc, hg_act, ← Category.assoc, hτ'g]; rfl
    · rw [(τ' (Φ v)).2, (pushPt (act' m) (act'_over m) (τ' v)).2]

end TraceTransport

/-! ## Symmetry of a line bundle descends along an injective ring map -/

section Symmetric

/-- U4 step: the inverse of a group law commutes with a morphism of bases.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_Polarisation_IsSymmetric_pullback_of_isPullback.lean`, lemma `SYMBC.inv_natural`
(checked against source). -/
theorem inv_natural {S : Type} [CommRing S] {A T T' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (t : T ⟶ Spec (CommRingCat.of S)) (t' : T' ⟶ Spec (CommRingCat.of S))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) =
      L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t
  letI := L.pointGroup t'
  let F : SchemeHomOver t f →* SchemeHomOver t' f :=
    MonoidHom.mk' (GoodReductionJacobian.schemeHomOverComp ψ hψ) (fun a b => L.mul_natural t t' ψ hψ a b)
  exact map_inv F x

/-- U4 step: the inverse of a group law depends only on the underlying morphisms.
Source: FLT at 6e837e75, the Sol file of `Polarisation.IsSymmetric.pullback_of_isPullback`, lemma `SYMBC.inv_coe_congr`
(checked against source). -/
theorem inv_coe_congr {S : Type} [CommRing S] {A T : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (ht : t₁ = t₂)
    {P₁ : SchemeHomOver t₁ f} {P₂ : SchemeHomOver t₂ f} (hP : P₁.1 = P₂.1) :
    (L.inv t₁ P₁).1 = (L.inv t₂ P₂).1 := by
  subst ht
  rw [Subtype.ext hP]

/-- U4 step: the inversion morphism commutes with a base-change morphism of group schemes.
Source: FLT at 6e837e75, the Sol file of `Polarisation.IsSymmetric.pullback_of_isPullback`, the step `hneg` of its
`solution` (checked against source). -/
theorem negMor_comp_of_isPullback {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')} {g : A' ⟶ A}
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
    (hmul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f'),
      (L'.mul t' P Q).1 ≫ g =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1) :
    Polarisation.negMor f' L' ≫ g = g ≫ Polarisation.negMor f L := by
  have hinv : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (P : SchemeHomOver t' f'),
      (L'.inv t' P).1 ≫ g =
        (L.inv (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩).1 := by
    intro T t' P
    letI := L'.pointGroup t'
    letI := L.pointGroup (t' ≫ Spec.map (CommRingCat.ofHom φ))
    let F : SchemeHomOver t' f' →* SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f :=
      MonoidHom.mk' (fun P => ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩)
        (fun a b => Subtype.ext (hmul t' a b))
    exact congrArg Subtype.val (map_inv F P)
  have lhs := hinv f' (Polarisation.idPt f')
  have rhs := congrArg Subtype.val (inv_natural L f (g ≫ f) g rfl (Polarisation.idPt f))
  simp only [GoodReductionJacobian.schemeHomOverComp_coe] at rhs
  change (L'.inv f' (Polarisation.idPt f')).1 ≫ g = g ≫ (L.inv f (Polarisation.idPt f)).1
  rw [lhs, rhs]
  apply inv_coe_congr L hg.w.symm
  simp only [Polarisation.idPt, GoodReductionJacobian.schemeHomOverComp_coe, Category.id_comp, Category.comp_id]

/-- U4 step: symmetry of an invertible sheaf on an abelian scheme over `T` descends from its base change along an
injective ring map `φ : T →+* R`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.Polarisation.LocIsoOnBase.of_pullback_of_isPullback_of_injective`
(`Theorems/Thm_AlgebraicGeometry_Polarisation_LocIsoOnBase_of_pullback_of_isPullback_of_injective.lean` l.19; ported;
statement checked against source) applied to `[-1]^* 𝓛` and `𝓛`, with Def. `Polarisation.IsSymmetric`
(`Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean`; checked against source). -/
theorem isSymmetric_of_isPullback_of_injective {T R : Type} [CommRing T] [CommRing R] (φ : T →+* R)
    (hφ : Function.Injective φ) {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of T)}
    {f' : A' ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw T f) (L' : RelativeGroupLaw R f')
    (hA : AbelianSchemePropertyBundle T f) {g : A' ⟶ A}
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (hmul : ∀ {T' : Scheme.{0}} (t' : T' ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t' f'),
      (L'.mul t' P Q).1 ≫ g =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (𝓛' : A'.Modules)
    (e : (Scheme.Modules.pullback g).obj 𝓛 ≅ 𝓛') (h : Polarisation.IsSymmetric f' L' 𝓛') :
    Polarisation.IsSymmetric f L 𝓛 := by
  have hneg := negMor_comp_of_isPullback φ hg L L' hmul
  have e0 : (Scheme.Modules.pullback (Polarisation.negMor f' L')).obj ((Scheme.Modules.pullback g).obj 𝓛) ≅
      (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback (Polarisation.negMor f L)).obj 𝓛) :=
    (Scheme.Modules.pullbackComp (Polarisation.negMor f' L') g).app 𝓛 ≪≫
      (Scheme.Modules.pullbackCongr hneg).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp g (Polarisation.negMor f L)).app 𝓛).symm
  have hdown : Polarisation.LocIsoOnBase f'
      ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback (Polarisation.negMor f L)).obj 𝓛))
      ((Scheme.Modules.pullback g).obj 𝓛) := by
    intro s
    obtain ⟨U, hs, ⟨e'⟩⟩ := h s
    exact ⟨U, hs, ⟨(Scheme.Modules.pullback _).mapIso
        (e0.symm ≪≫ (Scheme.Modules.pullback (Polarisation.negMor f' L')).mapIso e) ≪≫ e' ≪≫
      (Scheme.Modules.pullback _).mapIso e.symm⟩⟩
  exact Polarisation.LocIsoOnBase.of_pullback_of_isPullback_of_injective φ hφ L hA
    ((Scheme.Modules.pullback (Polarisation.negMor f L)).obj 𝓛) 𝓛
    (Scheme.Modules.IsInvertible.pullback _ h𝓛) h𝓛 g hg hdown

end Symmetric

/-! ## U4.1: Weil structures extend over a discrete valuation ring -/

/-- U4 body (`weilStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing`): a Weil structure on the base
change to the fraction field `K` of a discrete valuation ring `𝒪` extends to `𝒪`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.exists_isPullback_algebraMap_of_isDiscreteValuationRing`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing.lean`
l.13; statement checked against source), its Sol lemma `QMValExtDVR.main`, adapted from `QMStructure` to W1's
`WeilStructure`: the level-point and canonical-polarisation steps are replaced by the Rosati step (FLT's Thm.
`GoodReductionJacobian.RelativeGroupLaw.rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing`,
ported) and the symmetry step (`isSymmetric_of_isPullback_of_injective`). -/
theorem weilStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing_aux (O : Type) [CommRing O]
    (star : O → O) (sig : ℕ) {g d n : ℕ} (_hn : 3 ≤ n)
    (𝒪 : Type) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] (K : Type) [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K] (_hn' : IsUnit ((n : ℕ) : 𝒪))
    (X𝒪 : PolarisedAbelianScheme g d n 𝒪) (XK : PolarisedAbelianScheme g d n K)
    (hbc : PolarisedAbelianScheme.IsPullback (algebraMap 𝒪 K) X𝒪 XK) (wK : WeilStructure O star sig XK) :
    ∃ w𝒪 : WeilStructure O star sig X𝒪, WeilStructure.IsPullback (algebraMap 𝒪 K) w𝒪 wK := by
  classical
  obtain ⟨gA, hg, hmul, hP, hpol⟩ := hbc
  obtain ⟨act', act'_over, hcompat, -, act'_hom, act'_one, act'_mul, act'_add⟩ :=
    WeilModuliU4Action.weilAction_exists_extension_of_isDiscreteValuationRing
      X𝒪.L X𝒪.bundle XK.L gA hg hmul wK.act wK.act_over wK.act_hom wK.act_one wK.act_mul wK.act_add
  have act'_trace : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : 𝒪 →+* k)
      (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
      (τ : V → SchemeHomOver (tangentBase k sk) X𝒪.f), Function.Injective τ →
      (∀ P : SchemeHomOver (tangentBase k sk) X𝒪.f, P ∈ Set.range τ ↔ IsTangentVector X𝒪.L k sk P) →
      (∀ v w : V, τ (v + w) = X𝒪.L.mul (tangentBase k sk) (τ v) (τ w)) →
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
      ∀ (x : O) (Φ : V →ₗ[k] V), (∀ v : V, τ (Φ v) = pushPt (act' x) (act'_over x) (τ v)) →
      ∀ m : ℤ, x + star x = (m : O) → LinearMap.trace k V Φ = ((sig * m : ℤ) : k) := by
    refine WeilModuliU4Trace.weilTrace_eq_of_forall_injective star sig X𝒪.L X𝒪.comm X𝒪.bundle.smooth
      act' act'_over act'_hom ?_
    intro k _ _ sk hsk
    have hs : (IsFractionRing.lift (K := K) hsk).comp (algebraMap 𝒪 K) = sk :=
      RingHom.ext fun x => IsFractionRing.lift_algebraMap hsk x
    exact trace_of_square star sig (algebraMap 𝒪 K) XK.L wK.act wK.act_over wK.act_trace X𝒪.L act' act'_over gA hg
      hmul hcompat k sk (IsFractionRing.lift (K := K) hsk) hs
  have hros : Polarisation.RosatiCompatible X𝒪.f X𝒪.L X𝒪.pol act' act'_over star :=
    GoodReductionJacobian.RelativeGroupLaw.rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing
      𝒪 K X𝒪.f X𝒪.L X𝒪.comm X𝒪.bundle XK.f XK.L gA hg hmul act' act'_over wK.act wK.act_over hcompat star
      X𝒪.pol X𝒪.pol_isInvertible XK.pol hpol wK.rosati
  have hsym : Polarisation.IsSymmetric X𝒪.f X𝒪.L X𝒪.pol :=
    isSymmetric_of_isPullback_of_injective (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K) X𝒪.L XK.L X𝒪.bundle hg
      hmul X𝒪.pol X𝒪.pol_isInvertible XK.pol hpol.some wK.symmetric
  refine ⟨⟨act', act'_over, act'_hom, act'_one, act'_mul, act'_add, act'_trace, hros, hsym⟩, ?_⟩
  exact ⟨gA, ⟨hg, hmul, hP, WeilModuliU5Proofs.locIsoOnBase_of_iso XK.f hpol.some⟩, hcompat⟩

/-! ## U4: a scheme representing Weil structures is universally closed -/

section Comp

variable {g d n : ℕ}

/-- U4 step: the group law depends only on the underlying morphisms of its arguments.
Source: FLT at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_universallyClosed_of_represents_of_finiteType.lean`,
lemma `P2mKcBProperFT.mul_val_congr` (checked against source). -/
theorem mul_val_congr {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {T : Scheme.{0}} {u u' : T ⟶ Spec (CommRingCat.of S)} (h : u = u')
    (P Q : SchemeHomOver u f) (P' Q' : SchemeHomOver u' f) (hP : P.1 = P'.1) (hQ : Q.1 = Q'.1) :
    (L.mul u P Q).1 = (L.mul u' P' Q').1 := by
  subst h
  obtain rfl : P = P' := Subtype.ext hP
  obtain rfl : Q = Q' := Subtype.ext hQ
  rfl

/-- U4 step: `Spec` of a composite of ring maps.
Source: FLT at 6e837e75, the Sol file of `QMStructure.universallyClosed_of_represents_of_finiteType`, lemma
`P2mKcBProperFT.spec_map_comp` (checked against source). -/
theorem spec_map_comp {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S')
    (ψ : S' →+* S'') :
    Spec.map (CommRingCat.ofHom (ψ.comp φ)) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

/-- U4 step: base changes of polarised abelian schemes compose.
Source: FLT at 6e837e75, the Sol file of `QMStructure.universallyClosed_of_represents_of_finiteType`, lemma
`P2mKcBProperFT.isPullback_comp` (checked against source). -/
theorem isPullback_comp {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] {φ : S →+* S'}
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

end Comp

/-- U4 body (`weilStructure_universallyClosed_of_represents`): a quasi-compact scheme locally of finite type over a
finitely generated `ℤ`-algebra that represents Weil structures on base changes of `X` is universally closed.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.universallyClosed_of_represents_of_finiteType`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_universallyClosed_of_represents_of_finiteType.lean`
l.13; statement checked against source), its Sol lemma `P2mKcBProperFT.universallyClosed_of_qmExtension`, adapted from
`QMStructure` with unbundled clauses to W1's `WeilStructure` with `WeilStructure.Represents`; the extension input is
`weilStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing_aux`. -/
theorem weilStructure_universallyClosed_of_represents_aux (O : Type) [CommRing O] (star : O → O) (sig : ℕ)
    {g d n : ℕ} (hn : 3 ≤ n) (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (hn' : IsUnit ((n : ℕ) : R))
    (X : PolarisedAbelianScheme g d n R) (Z : Scheme.{0}) (ζ : Z ⟶ Spec (CommRingCat.of R))
    (ptZ : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T),
      PolarisedAbelianScheme.IsPullback φ X X' → WeilStructure O star sig X' →
        SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ)
    (hrep : WeilStructure.Represents O star sig X ζ ptZ) (hqc : QuasiCompact ζ)
    (hlft : LocallyOfFiniteType ζ) : UniversallyClosed ζ := by
  have := hqc
  have := hlft
  refine AlgebraicGeometry.universallyClosed_of_forall_isDiscreteValuationRing_finite_residueField_hasLift ζ
    fun S _ _ => ?_
  let φ : R →+* S.R := (Spec.preimage S.i₂).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = S.i₂ := Spec.map_preimage S.i₂
  have hnO : IsUnit ((n : ℕ) : S.R) := by simpa only [map_natCast] using hn'.map φ
  obtain ⟨XO, hXO⟩ := PolarisedAbelianScheme.exists_isPullback φ X
  obtain ⟨XK, hXK⟩ := PolarisedAbelianScheme.exists_isPullback (algebraMap S.R S.K) XO
  have hXK' : PolarisedAbelianScheme.IsPullback ((algebraMap S.R S.K).comp φ) X XK := isPullback_comp hXO hXK
  let zK : SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap S.R S.K).comp φ))) ζ :=
    ⟨S.i₁, by rw [spec_map_comp, hφ]; exact S.commSq.w⟩
  obtain ⟨wK, hwK⟩ := hrep.surj S.K _ XK hXK' zK
  obtain ⟨wO, hwO⟩ :=
    weilStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing_aux O star sig hn S.R S.K hnO XO XK hXK wK
  have hnat := hrep.nat S.R S.K φ _ (algebraMap S.R S.K) rfl XO XK hXO hXK' wO wK hwO
  rw [hwK] at hnat
  exact CommSq.HasLift.mk'
    { l := (ptZ S.R φ XO hXO wO).1
      fac_left := hnat.symm
      fac_right := by rw [(ptZ S.R φ XO hXO wO).2, hφ] }

end HodgeLean.Foundations.Library.Families.WeilModuliU4Proofs

end
