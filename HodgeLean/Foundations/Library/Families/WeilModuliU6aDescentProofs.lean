/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_act_laws_of_forall_comp_eq_of_forall_away.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_act_laws_of_forall_comp_eq_of_forall_away.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_act_comp_eq_of_forall_away_of_isMaximalOrder.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_forall_isPullback_of_forall_away_of_isMaximalOrder_of_isUnit_two.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU5
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_IsSymmetric_of_forall_away
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_RosatiCompatible_of_forall_away_of_isInvertible
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isPullback_specMap_awayToAwayRight_awayToAwayLeft

@[expose] public section

/-! # U6a (W3a.2): Zariski descent of Weil structures, the body

Proof of `WeilModuli.weilStructure_exists_forall_isPullback_of_forall_away` (`WeilModuliU6aDescent.lean`). It adapts
FLT's QM descent chain (anthropics/fermats-last-theorem at 6e837e75, the `P2M/Sol` files of
`PolarisedAbelianScheme.QMStructure.exists_forall_isPullback_of_forall_away_of_isMaximalOrder_of_isUnit_two`,
`QMStructure.exists_act_of_forall_away_of_isMaximalOrder`,
`QMStructure.exists_act_comp_eq_of_forall_away_of_isMaximalOrder` and
`QMStructure.act_laws_of_forall_comp_eq_of_forall_away`) to W1's `WeilStructure`:

- the action is glued along the open cover of `X.A` by the base changes `c i : (Xl i).A ⟶ X.A` (`exists_act_comp_eq`);
  on overlaps the two charts agree because base-change morphisms at level `n ≥ 3` are unique
  (`SatisfyingUniversalFamily.isLocalPullbackHom_unique`, FLT's ported rigidity), where the QM node uses FLT's
  `iso_hom_comp_eq_of_isPullback_of_isPullback_of_three_le` (global polarisation iso; W1's isomorphisms keep it only
  locally on the base);
- the group-law, unit, product, additivity and tangent-trace laws are checked chart by chart, as in FLT's
  `act_laws_of_forall_comp_eq_of_forall_away` (the trace now with the value `sig * m`);
- the two fields a QM structure does not have, Rosati compatibility and symmetry, descend by FLT's generic
  `Polarisation.RosatiCompatible.of_forall_away_of_isInvertible` and `Polarisation.IsSymmetric.of_forall_away`
  (ported for this unit); the QM level point and canonical polarisation have no Weil counterpart. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU6aDescentProofs

/-! ## Covers of the base by the charts `Spec S[1/r i]` -/

/-- U6a step: a point of `Spec S` lies in one of the basic opens `D(r i)` when the `r i` generate the unit ideal.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_act_laws_of_forall_comp_eq_of_forall_away.lean`, the step
`hpt` (checked against source). -/
theorem exists_mem_basicOpen {S : Type} [CommRing S] {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (s : ↥(Spec (CommRingCat.of S))) : ∃ i, s ∈ (PrimeSpectrum.basicOpen (r i) : Set (PrimeSpectrum S)) := by
  have hx : ¬ (Set.range r ⊆ (s.asIdeal : Set S)) := by
    intro hsub
    have : (⊤ : Ideal S) ≤ s.asIdeal := hr ▸ Ideal.span_le.mpr hsub
    exact s.isPrime.ne_top (top_le_iff.mp this)
  obtain ⟨_, ⟨i, rfl⟩, hri⟩ := Set.not_subset.mp hx
  exact ⟨i, hri⟩

/-- U6a step: over the preimage of `D(a)`, a morphism to `Spec S` factors through `Spec S[1/a]`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.act_laws_of_forall_comp_eq_of_forall_away`, the step `chart`
(checked against source). -/
theorem exists_chart {S : Type} [CommRing S] (a : S) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) :
    ∃ τ : ((t ⁻¹ᵁ (PrimeSpectrum.basicOpen a) : T.Opens) : Scheme.{0}) ⟶
        Spec (CommRingCat.of (Localization.Away a)),
      τ ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away a))) =
        (t ⁻¹ᵁ (PrimeSpectrum.basicOpen a)).ι ≫ t := by
  have := IsOpenImmersion.of_isLocalization (S := Localization.Away a) a
  refine ⟨IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away a))))
    ((t ⁻¹ᵁ (PrimeSpectrum.basicOpen a)).ι ≫ t) ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨y, rfl⟩
  have hy : t.base y.1 ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum S)) := y.2
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away a) a] at hy
  obtain ⟨s', hs'⟩ := hy
  exact ⟨s', by rw [Scheme.Hom.comp_apply]; exact hs'⟩

/-- U6a step: a point of `X` over a chart of the base lifts through a pullback square.
Source: FLT at 6e837e75, the Sol file of `QMStructure.act_laws_of_forall_comp_eq_of_forall_away`, the step `liftPt`
(checked against source). -/
theorem exists_lift_pt {S S' : Type} [CommRing S] [CommRing S'] {φ : S →+* S'} {A A' : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')} {c : A' ⟶ A}
    (hpb : IsPullback c f' f (Spec.map (CommRingCat.ofHom φ))) {T T' : Scheme.{0}}
    {t : T ⟶ Spec (CommRingCat.of S)} (τ : T' ⟶ Spec (CommRingCat.of S')) (ι : T' ⟶ T)
    (hι : τ ≫ Spec.map (CommRingCat.ofHom φ) = ι ≫ t) (P : SchemeHomOver t f) :
    ∃ P' : SchemeHomOver τ f', P'.1 ≫ c = ι ≫ P.1 :=
  ⟨⟨hpb.lift (ι ≫ P.1) τ (by rw [Category.assoc, P.2, hι]), hpb.lift_snd _ _ _⟩, hpb.lift_fst _ _ _⟩

/-- U6a step: the product of a relative group law depends only on the underlying morphisms of its arguments and on
the base point.
Source: FLT at 6e837e75, the Sol file of `QMStructure.act_laws_of_forall_comp_eq_of_forall_away`, lemma
`mul_fst_congr'` (checked against source). -/
theorem mul_coe_congr {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (ht : t₁ = t₂)
    {x₁ y₁ : SchemeHomOver t₁ f} {x₂ y₂ : SchemeHomOver t₂ f} (hx : x₁.1 = x₂.1) (hy : y₁.1 = y₂.1) :
    (L.mul t₁ x₁ y₁).1 = (L.mul t₂ x₂ y₂).1 := by
  subst ht
  rw [Subtype.ext hx, Subtype.ext hy]

/-- U6a step: the unit of a relative group law depends only on the base point.
Source: FLT at 6e837e75, the Sol file of `QMStructure.act_laws_of_forall_comp_eq_of_forall_away`, lemma `one_fst_congr`
(checked against source). -/
theorem one_coe_congr {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (ht : t₁ = t₂) :
    (L.one t₁).1 = (L.one t₂).1 := by
  subst ht
  rfl

/-- U6a step: an idempotent point of a relative group law is the unit.
Source: FLT at 6e837e75, the Sol file of `QMStructure.act_laws_of_forall_comp_eq_of_forall_away`, lemma
`eq_one_of_mul_self` (checked against source). -/
theorem eq_one_of_mul_self {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (e : SchemeHomOver t f)
    (h : L.mul t e e = e) : e = L.one t := by
  calc e = L.mul t (L.one t) e := (L.one_mul t e).symm
    _ = L.mul t (L.mul t (L.inv t e) e) e := by rw [L.inv_mul_cancel]
    _ = L.mul t (L.inv t e) (L.mul t e e) := L.mul_assoc t _ _ _
    _ = L.mul t (L.inv t e) e := by rw [h]
    _ = L.one t := L.inv_mul_cancel t e

/-- U6a step: `S → S[1/a] → S[1/(a b)]` is the localization map.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_act_comp_eq_of_forall_away_of_isMaximalOrder`, lemma
`awayRight_comp` (checked against source). -/
theorem awayToAwayRight_comp {S : Type} [CommRing S] (a b : S) :
    (IsLocalization.Away.awayToAwayRight a b : Localization.Away a →+* Localization.Away (a * b)).comp
        (algebraMap S (Localization.Away a)) = algebraMap S (Localization.Away (a * b)) :=
  RingHom.ext fun s => IsLocalization.Away.awayToAwayRight_eq a b s

/-- U6a step: `S → S[1/b] → S[1/(a b)]` is the localization map.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_act_comp_eq_of_forall_away_of_isMaximalOrder`, lemma
`awayLeft_comp` (checked against source). -/
theorem awayToAwayLeft_comp {S : Type} [CommRing S] (a b : S) :
    (IsLocalization.Away.awayToAwayLeft b a : Localization.Away b →+* Localization.Away (a * b)).comp
        (algebraMap S (Localization.Away b)) = algebraMap S (Localization.Away (a * b)) :=
  RingHom.ext fun s => IsLocalization.Away.awayToAwayLeft_eq b a s

/-- U6a step: `Spec` of `S → S[1/a] → S[1/(a b)]`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_act_comp_eq_of_forall_away_of_isMaximalOrder`, lemma
`spec_awayRight_comp` (checked against source). -/
theorem specMap_awayToAwayRight_comp {S : Type} [CommRing S] (a b : S) :
    Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight a b :
        Localization.Away a →+* Localization.Away (a * b))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away a))) =
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (a * b)))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, awayToAwayRight_comp]

/-- U6a step: `Spec` of `S → S[1/b] → S[1/(a b)]`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_act_comp_eq_of_forall_away_of_isMaximalOrder`, lemma
`spec_awayLeft_comp` (checked against source). -/
theorem specMap_awayToAwayLeft_comp {S : Type} [CommRing S] (a b : S) :
    Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayLeft b a :
        Localization.Away b →+* Localization.Away (a * b))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away b))) =
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (a * b)))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, awayToAwayLeft_comp]

/-! ## Gluing the action -/

section Glue

variable {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}
  {S : Type} [CommRing S] {X : PolarisedAbelianScheme g d n S} {k : ℕ} {r : Fin k → S}
  {Xl : ∀ i, PolarisedAbelianScheme g d n (Localization.Away (r i))}
  {wl : ∀ i, WeilStructure O star sig (Xl i)} {c : ∀ i, (Xl i).A ⟶ X.A}

/-- U6a step: on the overlap of two charts the local actions, pushed to `X`, agree. Both base changes of the chart
structures to `S[1/(r i r j)]` are isomorphic (`hagree`), and the two composite base-change morphisms into `X` agree by
rigidity at level `n ≥ 3`.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_act_comp_eq_of_forall_away_of_isMaximalOrder`, the step
`key` (adapted from `QMStructure` to `WeilStructure`: W1's isomorphisms carry the polarisation only locally on the
base, so the uniqueness step is `SatisfyingUniversalFamily.isLocalPullbackHom_unique`, from FLT's ported
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally`; checked against source). -/
theorem act_chart_agree (hn : 3 ≤ n) (hn' : IsUnit ((n : ℕ) : S))
    (hagree : ∀ (i j : Fin k)
      (Y : PolarisedAbelianScheme g d n (Localization.Away (r i * r j))) (w : WeilStructure O star sig Y)
      (Y' : PolarisedAbelianScheme g d n (Localization.Away (r i * r j))) (w' : WeilStructure O star sig Y'),
      WeilStructure.IsPullback
        (IsLocalization.Away.awayToAwayRight (r i) (r j) :
          Localization.Away (r i) →+* Localization.Away (r i * r j)) (wl i) w →
      WeilStructure.IsPullback
        (IsLocalization.Away.awayToAwayLeft (r j) (r i) :
          Localization.Away (r j) →+* Localization.Away (r i * r j)) (wl j) w' →
      WeilStructure.Iso w w')
    (hc : ∀ i, SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))) X (Xl i) (c i))
    (x : O) (i j : Fin k) :
    pullback.fst (c i) (c j) ≫ ((wl i).act x ≫ c i) = pullback.snd (c i) (c j) ≫ ((wl j).act x ≫ c j) := by
  have hcart := AlgebraicGeometry.isPullback_specMap_awayToAwayRight_awayToAwayLeft (r i) (r j)
  have wP : (pullback.fst (c i) (c j) ≫ (Xl i).f) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) =
      (pullback.snd (c i) (c j) ≫ (Xl j).f) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) := by
    rw [Category.assoc, ← (hc i).fst.w, ← Category.assoc, pullback.condition, Category.assoc, (hc j).fst.w,
      Category.assoc]
  obtain ⟨Y, hY⟩ := PolarisedAbelianScheme.exists_isPullback
    (IsLocalization.Away.awayToAwayRight (r i) (r j) : Localization.Away (r i) →+* Localization.Away (r i * r j))
    (Xl i)
  obtain ⟨sY, hsY⟩ := WeilStructure.exists_isPullback _ hY (wl i)
  obtain ⟨Y', hY'⟩ := PolarisedAbelianScheme.exists_isPullback
    (IsLocalization.Away.awayToAwayLeft (r j) (r i) : Localization.Away (r j) →+* Localization.Away (r i * r j))
    (Xl j)
  obtain ⟨sY', hsY'⟩ := WeilStructure.exists_isPullback _ hY' (wl j)
  obtain ⟨e, he, eact⟩ := hagree i j Y sY Y' sY' hsY hsY'
  obtain ⟨qi, hqi, qiact⟩ := hsY
  obtain ⟨qj, hqj, qjact⟩ := hsY'
  have hGi := ((hc i).comp hqi).congr_base (specMap_awayToAwayRight_comp (r i) (r j))
  have hGj' := ((hc j).comp hqj).congr_base (specMap_awayToAwayLeft_comp (r i) (r j))
  have hGj := (hGj'.comp he).congr_base (Category.id_comp _)
  have hmu : IsUnit ((n : ℕ) : Localization.Away (r i * r j)) := by
    simpa using hn'.map (algebraMap S (Localization.Away (r i * r j)))
  have hrig : e.hom ≫ (qj ≫ c j) = qi ≫ c i :=
    SatisfyingUniversalFamily.isLocalPullbackHom_unique hn _ hmu hGj hGi
  let fP := hcart.lift (pullback.fst (c i) (c j) ≫ (Xl i).f) (pullback.snd (c i) (c j) ≫ (Xl j).f) wP
  have hfP₁ := hcart.lift_fst (pullback.fst (c i) (c j) ≫ (Xl i).f) (pullback.snd (c i) (c j) ≫ (Xl j).f) wP
  have hfP₂ := hcart.lift_snd (pullback.fst (c i) (c j) ≫ (Xl i).f) (pullback.snd (c i) (c j) ≫ (Xl j).f) wP
  let θ : pullback (c i) (c j) ⟶ Y.A := hqi.fst.lift (pullback.fst (c i) (c j)) fP hfP₁.symm
  have hθ₁ : θ ≫ qi = pullback.fst (c i) (c j) := hqi.fst.lift_fst _ _ _
  have hθ₂ : θ ≫ Y.f = fP := hqi.fst.lift_snd _ _ _
  let θ' : pullback (c i) (c j) ⟶ Y'.A := hqj.fst.lift (pullback.snd (c i) (c j)) fP hfP₂.symm
  have hθ'₁ : θ' ≫ qj = pullback.snd (c i) (c j) := hqj.fst.lift_fst _ _ _
  have hθ'₂ : θ' ≫ Y'.f = fP := hqj.fst.lift_snd _ _ _
  have hθe : θ ≫ e.hom = θ' := by
    apply hGj'.fst.hom_ext
    · rw [Category.assoc, hrig, ← Category.assoc, hθ₁, pullback.condition, ← Category.assoc, hθ'₁]
    · rw [Category.assoc, he.fst.w, Category.comp_id, hθ₂, hθ'₂]
  calc pullback.fst (c i) (c j) ≫ ((wl i).act x ≫ c i)
      = θ ≫ (sY.act x ≫ qi) ≫ c i := by rw [qiact, ← hθ₁]; simp only [Category.assoc]
    _ = θ ≫ sY.act x ≫ e.hom ≫ qj ≫ c j := by rw [hrig]; simp only [Category.assoc]
    _ = θ' ≫ sY'.act x ≫ qj ≫ c j := by
        rw [← Category.assoc (sY.act x), eact, Category.assoc, ← Category.assoc θ, hθe]
    _ = pullback.snd (c i) (c j) ≫ ((wl j).act x ≫ c j) := by
        rw [← Category.assoc (sY'.act x), qjact, ← hθ'₁]; simp only [Category.assoc]

/-- U6a step: the charts `c i` of `X.A` form an open cover.
Source: FLT at 6e837e75, the Sol file of `QMStructure.exists_act_comp_eq_of_forall_away_of_isMaximalOrder`, the steps
`hopen` and `hcov` (checked against source). -/
theorem exists_mem_range_chart (hr : Ideal.span (Set.range r) = ⊤)
    (hc : ∀ i, SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))) X (Xl i) (c i))
    (x : ↥X.A) : ∃ (i : Fin k) (y : ↥(Xl i).A), (c i).base y = x := by
  obtain ⟨i, hmem⟩ := exists_mem_basicOpen r hr (X.f.base x)
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (r i)) (r i)] at hmem
  obtain ⟨s', hs'⟩ := hmem
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := X.f)
    (g := Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))) x s' hs'.symm
  refine ⟨i, ((hc i).fst.isoPullback).inv.base z, ?_⟩
  rw [← Scheme.Hom.comp_apply, (hc i).fst.isoPullback_inv_fst]
  exact hz1

/-- U6a step: the chart `c i` is an open immersion.
Source: Mathlib `CategoryTheory.MorphismProperty.of_isPullback` and `AlgebraicGeometry.IsOpenImmersion.of_isLocalization`
(checked against Mathlib source). -/
theorem isOpenImmersion_chart
    (hc : ∀ i, SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))) X (Xl i) (c i))
    (i : Fin k) : IsOpenImmersion (c i) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hc i).fst.flip
    (IsOpenImmersion.of_isLocalization (S := Localization.Away (r i)) (r i))

/-- U6a step: the local actions glue to an action on `X.A` over the base, restricting to them on the charts.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.exists_act_comp_eq_of_forall_away_of_isMaximalOrder`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_act_comp_eq_of_forall_away_of_isMaximalOrder.lean`;
adapted from `QMStructure` to `WeilStructure`; checked against source). -/
theorem exists_act_comp_eq (hn : 3 ≤ n) (hn' : IsUnit ((n : ℕ) : S)) (hr : Ideal.span (Set.range r) = ⊤)
    (hagree : ∀ (i j : Fin k)
      (Y : PolarisedAbelianScheme g d n (Localization.Away (r i * r j))) (w : WeilStructure O star sig Y)
      (Y' : PolarisedAbelianScheme g d n (Localization.Away (r i * r j))) (w' : WeilStructure O star sig Y'),
      WeilStructure.IsPullback
        (IsLocalization.Away.awayToAwayRight (r i) (r j) :
          Localization.Away (r i) →+* Localization.Away (r i * r j)) (wl i) w →
      WeilStructure.IsPullback
        (IsLocalization.Away.awayToAwayLeft (r j) (r i) :
          Localization.Away (r j) →+* Localization.Away (r i * r j)) (wl j) w' →
      WeilStructure.Iso w w')
    (hc : ∀ i, SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))) X (Xl i) (c i)) :
    ∃ act : O → (X.A ⟶ X.A), (∀ x, act x ≫ X.f = X.f) ∧ ∀ i x, (wl i).act x ≫ c i = c i ≫ act x := by
  let 𝒰 : X.A.OpenCover := Scheme.Cover.mkOfCovers (Fin k) (fun i => (Xl i).A) c
    (exists_mem_range_chart hr hc) (fun i => isOpenImmersion_chart hc i)
  refine ⟨fun x => 𝒰.glueMorphisms (fun i => (wl i).act x ≫ c i) (act_chart_agree hn hn' hagree hc x), ?_, ?_⟩
  · intro x
    refine 𝒰.hom_ext _ _ fun (i : Fin k) => ?_
    have hi : c i ≫ 𝒰.glueMorphisms (fun i => (wl i).act x ≫ c i) (act_chart_agree hn hn' hagree hc x) =
        (wl i).act x ≫ c i :=
      Scheme.Cover.ι_glueMorphisms 𝒰 (fun i => (wl i).act x ≫ c i) (act_chart_agree hn hn' hagree hc x) i
    change c i ≫ 𝒰.glueMorphisms (fun i => (wl i).act x ≫ c i) (act_chart_agree hn hn' hagree hc x) ≫ X.f =
      c i ≫ X.f
    rw [← Category.assoc, hi, Category.assoc, (hc i).fst.w, ← Category.assoc, (wl i).act_over]
  · intro i x
    exact (Scheme.Cover.ι_glueMorphisms 𝒰 (fun i => (wl i).act x ≫ c i) _ i).symm

/-! ## The laws of the glued action, chart by chart -/

/-- U6a step: the glued action respects the group law.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.act_laws_of_forall_comp_eq_of_forall_away`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_act_laws_of_forall_comp_eq_of_forall_away.lean`), its
first clause (adapted from `QMStructure` to `WeilStructure`; checked against source). -/
theorem act_hom_of_charts (hr : Ideal.span (Set.range r) = ⊤)
    (hc : ∀ i, SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))) X (Xl i) (c i))
    (act : O → (X.A ⟶ X.A)) (act_over : ∀ x, act x ≫ X.f = X.f)
    (hact : ∀ i x, (wl i).act x ≫ c i = c i ≫ act x)
    (x : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (P Q : SchemeHomOver t X.f) :
    pushPt (act x) (act_over x) (X.L.mul t P Q) =
      X.L.mul t (pushPt (act x) (act_over x) P) (pushPt (act x) (act_over x) Q) := by
  apply Subtype.ext
  let 𝒱 : T.OpenCover := Scheme.Cover.mkOfCovers (Fin k)
    (fun i => ((t ⁻¹ᵁ (PrimeSpectrum.basicOpen (r i)) : T.Opens) : Scheme.{0}))
    (fun i => (t ⁻¹ᵁ (PrimeSpectrum.basicOpen (r i))).ι)
    (fun y => by obtain ⟨i, hi⟩ := exists_mem_basicOpen r hr (t.base y); exact ⟨i, ⟨y, hi⟩, rfl⟩)
  refine 𝒱.hom_ext _ _ fun (i : Fin k) => ?_
  obtain ⟨hpb, hmul, -, -⟩ := hc i
  obtain ⟨τ, hτ⟩ := exists_chart (r i) t
  set ι := (t ⁻¹ᵁ (PrimeSpectrum.basicOpen (r i))).ι
  change ι ≫ (pushPt (act x) (act_over x) (X.L.mul t P Q)).1 = ι ≫ (X.L.mul t _ _).1
  obtain ⟨P', hP'⟩ := exists_lift_pt hpb τ ι hτ P
  obtain ⟨Q', hQ'⟩ := exists_lift_pt hpb τ ι hτ Q
  have nat₁ := congrArg Subtype.val (X.L.mul_natural t (ι ≫ t) ι rfl P Q)
  have nat₂ := congrArg Subtype.val (X.L.mul_natural t (ι ≫ t) ι rfl (pushPt (act x) (act_over x) P)
    (pushPt (act x) (act_over x) Q))
  have lhs : ι ≫ (X.L.mul t P Q).1 ≫ act x = ((Xl i).L.mul τ (pushPt ((wl i).act x) ((wl i).act_over x) P')
      (pushPt ((wl i).act x) ((wl i).act_over x) Q')).1 ≫ c i := by
    rw [← Category.assoc]
    change (GoodReductionJacobian.schemeHomOverComp ι rfl (X.L.mul t P Q)).1 ≫ act x = _
    rw [nat₁, ← congrArg Subtype.val ((wl i).act_hom x τ P' Q')]
    change _ = (((Xl i).L.mul τ P' Q').1 ≫ (wl i).act x) ≫ c i
    rw [Category.assoc, hact, ← Category.assoc, hmul]
    congr 1
    exact mul_coe_congr X.L hτ.symm hP'.symm hQ'.symm
  have rhs : ι ≫ (X.L.mul t (pushPt (act x) (act_over x) P) (pushPt (act x) (act_over x) Q)).1 =
      ((Xl i).L.mul τ (pushPt ((wl i).act x) ((wl i).act_over x) P')
        (pushPt ((wl i).act x) ((wl i).act_over x) Q')).1 ≫ c i := by
    change (GoodReductionJacobian.schemeHomOverComp ι rfl (X.L.mul t _ _)).1 = _
    rw [nat₂, hmul]
    refine mul_coe_congr X.L hτ.symm ?_ ?_
    · change ι ≫ P.1 ≫ act x = (P'.1 ≫ (wl i).act x) ≫ c i
      rw [Category.assoc, hact, ← Category.assoc, ← hP', Category.assoc]
    · change ι ≫ Q.1 ≫ act x = (Q'.1 ≫ (wl i).act x) ≫ c i
      rw [Category.assoc, hact, ← Category.assoc, ← hQ', Category.assoc]
  change ι ≫ (X.L.mul t P Q).1 ≫ act x = _
  rw [lhs, rhs]

/-- U6a step: the glued action is additive on points.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.act_laws_of_forall_comp_eq_of_forall_away`, its fourth
clause (adapted from `QMStructure` to `WeilStructure`; checked against source). -/
theorem act_add_of_charts (hr : Ideal.span (Set.range r) = ⊤)
    (hc : ∀ i, SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))) X (Xl i) (c i))
    (act : O → (X.A ⟶ X.A)) (act_over : ∀ x, act x ≫ X.f = X.f)
    (hact : ∀ i x, (wl i).act x ≫ c i = c i ≫ act x)
    (x y : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (P : SchemeHomOver t X.f) :
    pushPt (act (x + y)) (act_over (x + y)) P =
      X.L.mul t (pushPt (act x) (act_over x) P) (pushPt (act y) (act_over y) P) := by
  apply Subtype.ext
  let 𝒱 : T.OpenCover := Scheme.Cover.mkOfCovers (Fin k)
    (fun i => ((t ⁻¹ᵁ (PrimeSpectrum.basicOpen (r i)) : T.Opens) : Scheme.{0}))
    (fun i => (t ⁻¹ᵁ (PrimeSpectrum.basicOpen (r i))).ι)
    (fun z => by obtain ⟨i, hi⟩ := exists_mem_basicOpen r hr (t.base z); exact ⟨i, ⟨z, hi⟩, rfl⟩)
  refine 𝒱.hom_ext _ _ fun (i : Fin k) => ?_
  obtain ⟨hpb, hmul, -, -⟩ := hc i
  obtain ⟨τ, hτ⟩ := exists_chart (r i) t
  set ι := (t ⁻¹ᵁ (PrimeSpectrum.basicOpen (r i))).ι
  obtain ⟨P', hP'⟩ := exists_lift_pt hpb τ ι hτ P
  have nat₂ := congrArg Subtype.val (X.L.mul_natural t (ι ≫ t) ι rfl (pushPt (act x) (act_over x) P)
    (pushPt (act y) (act_over y) P))
  change ι ≫ P.1 ≫ act (x + y) = ι ≫ (X.L.mul t _ _).1
  have lhs : ι ≫ P.1 ≫ act (x + y) =
      ((Xl i).L.mul τ (pushPt ((wl i).act x) ((wl i).act_over x) P')
        (pushPt ((wl i).act y) ((wl i).act_over y) P')).1 ≫ c i := by
    rw [← Category.assoc, ← hP', Category.assoc, ← hact, ← Category.assoc]
    change (pushPt ((wl i).act (x + y)) ((wl i).act_over (x + y)) P').1 ≫ c i = _
    rw [congrArg Subtype.val ((wl i).act_add x y τ P')]
  have rhs : ι ≫ (X.L.mul t (pushPt (act x) (act_over x) P) (pushPt (act y) (act_over y) P)).1 =
      ((Xl i).L.mul τ (pushPt ((wl i).act x) ((wl i).act_over x) P')
        (pushPt ((wl i).act y) ((wl i).act_over y) P')).1 ≫ c i := by
    change (GoodReductionJacobian.schemeHomOverComp ι rfl (X.L.mul t _ _)).1 = _
    rw [nat₂, hmul]
    refine mul_coe_congr X.L hτ.symm ?_ ?_
    · change ι ≫ P.1 ≫ act x = (P'.1 ≫ (wl i).act x) ≫ c i
      rw [Category.assoc, hact, ← Category.assoc, ← hP', Category.assoc]
    · change ι ≫ P.1 ≫ act y = (P'.1 ≫ (wl i).act y) ≫ c i
      rw [Category.assoc, hact, ← Category.assoc, ← hP', Category.assoc]
  rw [lhs, rhs]

/-- U6a step: the glued action sends `1` to the identity.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.act_laws_of_forall_comp_eq_of_forall_away`, its second
clause (adapted from `QMStructure` to `WeilStructure`; checked against source). -/
theorem act_one_of_charts (hr : Ideal.span (Set.range r) = ⊤)
    (hc : ∀ i, SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))) X (Xl i) (c i))
    (act : O → (X.A ⟶ X.A)) (hact : ∀ i x, (wl i).act x ≫ c i = c i ≫ act x) : act 1 = 𝟙 X.A := by
  let 𝒰 : X.A.OpenCover := Scheme.Cover.mkOfCovers (Fin k) (fun i => (Xl i).A) c
    (exists_mem_range_chart hr hc) (fun i => isOpenImmersion_chart hc i)
  refine 𝒰.hom_ext _ _ fun (i : Fin k) => ?_
  change c i ≫ act 1 = c i ≫ 𝟙 X.A
  rw [← hact, (wl i).act_one, Category.id_comp, Category.comp_id]

/-- U6a step: the glued action is multiplicative (in FLT's order, `act (x * y) = act y ≫ act x`).
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.act_laws_of_forall_comp_eq_of_forall_away`, its third
clause (adapted from `QMStructure` to `WeilStructure`; checked against source). -/
theorem act_mul_of_charts (hr : Ideal.span (Set.range r) = ⊤)
    (hc : ∀ i, SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))) X (Xl i) (c i))
    (act : O → (X.A ⟶ X.A)) (hact : ∀ i x, (wl i).act x ≫ c i = c i ≫ act x) (x y : O) :
    act (x * y) = act y ≫ act x := by
  let 𝒰 : X.A.OpenCover := Scheme.Cover.mkOfCovers (Fin k) (fun i => (Xl i).A) c
    (exists_mem_range_chart hr hc) (fun i => isOpenImmersion_chart hc i)
  refine 𝒰.hom_ext _ _ fun (i : Fin k) => ?_
  change c i ≫ act (x * y) = c i ≫ act y ≫ act x
  rw [← hact, (wl i).act_mul x y, Category.assoc, hact, ← Category.assoc, hact, Category.assoc]

/-- U6a step: scaling a tangent vector does not move its base point.
Source: FLT at 6e837e75, the Sol file of `QMStructure.act_laws_of_forall_comp_eq_of_forall_away`, lemma
`tangentScale_tangentBase` (checked against source). -/
theorem tangentScale_tangentBase {R : Type} [CommRing R] {K : Type} [Field K] (sk : R →+* K) (a : K) :
    tangentScale K a ≫ tangentBase K sk = tangentBase K sk := by
  unfold tangentScale tangentBase
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext s <;> simp [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.map]

/-- U6a step: a base-change morphism respects the units of the group laws.
Source: FLT at 6e837e75, the Sol file of `QMStructure.act_laws_of_forall_comp_eq_of_forall_away`, the step `hone`
(checked against source). -/
theorem one_coe_comp {S S' : Type} [CommRing S] [CommRing S'] {φ : S →+* S'} {A A' : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')} {c : A' ⟶ A}
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
    (hpb : IsPullback c f' f (Spec.map (CommRingCat.ofHom φ)))
    (hmul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' f'),
      (L'.mul t' x y).1 ≫ c =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ c, by rw [Category.assoc, hpb.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ c, by rw [Category.assoc, hpb.w, ← Category.assoc, y.2]⟩).1)
    {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) :
    (L'.one t').1 ≫ c = (L.one (t' ≫ Spec.map (CommRingCat.ofHom φ))).1 := by
  let e' := L'.one t'
  let eb : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f :=
    ⟨e'.1 ≫ c, by rw [Category.assoc, hpb.w, ← Category.assoc, e'.2]⟩
  have hee : L.mul _ eb eb = eb := by
    apply Subtype.ext
    have := hmul t' e' e'
    rw [L'.one_mul] at this
    exact this.symm
  exact congrArg Subtype.val (eq_one_of_mul_self L _ eb hee)

/-- U6a step: the glued action has the tangent trace of signature `(sig, sig)`: a geometric point of `Spec S` factors
through a chart, where the trace condition is that of the chart structure.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.act_laws_of_forall_comp_eq_of_forall_away`, its fifth
clause (adapted from `QMStructure` to `WeilStructure`: the value is `sig * m`; checked against source). -/
theorem act_trace_of_charts (hr : Ideal.span (Set.range r) = ⊤)
    (hc : ∀ i, SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))) X (Xl i) (c i))
    (act : O → (X.A ⟶ X.A)) (act_over : ∀ x, act x ≫ X.f = X.f)
    (hact : ∀ i x, (wl i).act x ≫ c i = c i ≫ act x)
    (K : Type) [Field K] [IsAlgClosed K] (sk : S →+* K)
    (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V]
    (τ : V → SchemeHomOver (tangentBase K sk) X.f) (hτinj : Function.Injective τ)
    (hτrange : ∀ P : SchemeHomOver (tangentBase K sk) X.f, P ∈ Set.range τ ↔ IsTangentVector X.L K sk P)
    (hτadd : ∀ v w : V, τ (v + w) = X.L.mul (tangentBase K sk) (τ v) (τ w))
    (hτsmul : ∀ (a : K) (v : V), (τ (a • v)).1 = tangentScale K a ≫ (τ v).1)
    (x : O) (Φ : V →ₗ[K] V) (hΦ : ∀ v : V, τ (Φ v) = pushPt (act x) (act_over x) (τ v))
    (m : ℤ) (hm : x + star x = (m : O)) :
    LinearMap.trace K V Φ = ((sig * m : ℤ) : K) := by
  obtain ⟨i, hunit⟩ : ∃ i, IsUnit (sk (r i)) := by
    by_contra hno
    have hno' := not_exists.mp hno
    have hsub : Set.range r ⊆ (RingHom.ker sk : Set S) := by
      rintro _ ⟨i, rfl⟩
      exact (RingHom.mem_ker).mpr (not_ne_iff.mp fun h => hno' i (isUnit_iff_ne_zero.mpr h))
    have htop : (⊤ : Ideal S) ≤ RingHom.ker sk := hr ▸ Ideal.span_le.mpr hsub
    have : (1 : S) ∈ RingHom.ker sk := htop trivial
    exact one_ne_zero ((map_one sk).symm.trans ((RingHom.mem_ker).mp this))
  obtain ⟨hpb, hmul, -, -⟩ := hc i
  let σ : Localization.Away (r i) →+* K := IsLocalization.Away.lift (r i) (g := sk) hunit
  have hσ : σ.comp (algebraMap S (Localization.Away (r i))) = sk := IsLocalization.Away.lift_comp _ _
  have htb : tangentBase K sk =
      tangentBase K σ ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) := by
    rw [WeilModuliU5Proofs.tangentBase_comp, hσ]
  have hgp : geomPoint K sk =
      geomPoint K σ ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) := by
    rw [WeilModuliU5Proofs.geomPoint_comp, hσ]
  have w : ∀ v, (τ v).1 ≫ X.f =
      tangentBase K σ ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) :=
    fun v => by rw [(τ v).2, htb]
  let τl : V → SchemeHomOver (tangentBase K σ) (Xl i).f := fun v =>
    ⟨hpb.lift (τ v).1 (tangentBase K σ) (w v), hpb.lift_snd _ _ _⟩
  have hτl : ∀ v, (τl v).1 ≫ c i = (τ v).1 := fun v => hpb.lift_fst _ _ _
  have hone : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (Localization.Away (r i)))),
      ((Xl i).L.one t').1 ≫ c i =
        (X.L.one (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))))).1 :=
    fun t' => one_coe_comp X.L (Xl i).L hpb hmul t'
  refine (wl i).act_trace K σ V τl ?_ ?_ ?_ ?_ x Φ ?_ m hm
  · intro v w' hvw
    apply hτinj
    apply Subtype.ext
    rw [← hτl, ← hτl, hvw]
  · intro P'
    constructor
    · rintro ⟨v, rfl⟩
      change tangentZero K ≫ (τl v).1 = ((Xl i).L.one (geomPoint K σ)).1
      apply hpb.hom_ext
      · rw [Category.assoc, hτl, hone, ← one_coe_congr X.L hgp]
        exact (hτrange (τ v)).1 ⟨v, rfl⟩
      · rw [Category.assoc, (τl v).2, ((Xl i).L.one (geomPoint K σ)).2, WeilModuliU5Proofs.tangentZero_tangentBase]
    · intro hP'
      let P : SchemeHomOver (tangentBase K sk) X.f :=
        ⟨P'.1 ≫ c i, by rw [Category.assoc, hpb.w, ← Category.assoc, P'.2, htb]⟩
      have hPt : IsTangentVector X.L K sk P := by
        change tangentZero K ≫ P'.1 ≫ c i = (X.L.one (geomPoint K sk)).1
        rw [← Category.assoc, hP', hone, one_coe_congr X.L hgp]
      obtain ⟨v, hv⟩ := (hτrange P).2 hPt
      refine ⟨v, Subtype.ext ?_⟩
      apply hpb.hom_ext
      · rw [hτl, hv]
      · rw [(τl v).2, P'.2]
  · intro v w'
    apply Subtype.ext
    apply hpb.hom_ext
    · rw [hτl, hτadd, hmul]
      exact mul_coe_congr X.L htb (hτl v).symm (hτl w').symm
    · rw [(τl (v + w')).2, ((Xl i).L.mul (tangentBase K σ) (τl v) (τl w')).2]
  · intro a v
    apply hpb.hom_ext
    · rw [hτl, hτsmul, Category.assoc, hτl]
    · rw [(τl (a • v)).2, Category.assoc, (τl v).2, tangentScale_tangentBase]
  · intro v
    apply Subtype.ext
    apply hpb.hom_ext
    · change (τl (Φ v)).1 ≫ c i = ((τl v).1 ≫ (wl i).act x) ≫ c i
      rw [hτl, hΦ v, Category.assoc, hact, ← Category.assoc, hτl]
      rfl
    · rw [(τl (Φ v)).2, (pushPt ((wl i).act x) ((wl i).act_over x) (τl v)).2]

end Glue

/-! ## The body -/

/-- U6a body of `WeilModuli.weilStructure_exists_forall_isPullback_of_forall_away`: Weil structures on the charts of a
Zariski cover `Spec S[1/r i]` of an affine base, whose base changes to the overlaps are isomorphic, glue to a Weil
structure on `X` restricting to them.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
Thm. `PolarisedAbelianScheme.QMStructure.exists_forall_isPullback_of_forall_away_of_isMaximalOrder_of_isUnit_two`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_forall_isPullback_of_forall_away_of_isMaximalOrder_of_isUnit_two.lean`;
adapted from `QMStructure` to `WeilStructure`, with Rosati compatibility and symmetry descended by
Thm. `Polarisation.RosatiCompatible.of_forall_away_of_isInvertible` and Thm. `Polarisation.IsSymmetric.of_forall_away`;
checked against source). -/
theorem weilStructure_exists_forall_isPullback_of_forall_away_aux {O : Type} [CommRing O] {star : O → O}
    {sig : ℕ} {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    (X : PolarisedAbelianScheme g d n S) {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (Xl : ∀ i, PolarisedAbelianScheme g d n (Localization.Away (r i)))
    (hXl : ∀ i, PolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r i))) X (Xl i))
    (wl : ∀ i, WeilStructure O star sig (Xl i))
    (hagree : ∀ (i j : Fin k)
      (Y : PolarisedAbelianScheme g d n (Localization.Away (r i * r j))) (w : WeilStructure O star sig Y)
      (Y' : PolarisedAbelianScheme g d n (Localization.Away (r i * r j))) (w' : WeilStructure O star sig Y'),
      WeilStructure.IsPullback
        (IsLocalization.Away.awayToAwayRight (r i) (r j) :
          Localization.Away (r i) →+* Localization.Away (r i * r j)) (wl i) w →
      WeilStructure.IsPullback
        (IsLocalization.Away.awayToAwayLeft (r j) (r i) :
          Localization.Away (r j) →+* Localization.Away (r i * r j)) (wl j) w' →
      WeilStructure.Iso w w') :
    ∃ w : WeilStructure O star sig X,
      ∀ i, WeilStructure.IsPullback (algebraMap S (Localization.Away (r i))) w (wl i) := by
  classical
  choose c hpb hmul hP hpol using hXl
  have hc : ∀ i, SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))) X (Xl i) (c i) :=
    fun i => ⟨hpb i, hmul i, hP i, SatisfyingUniversalFamily.locIsoOnBase_of_iso (Xl i).f (hpol i).some⟩
  obtain ⟨act, act_over, hact⟩ := exists_act_comp_eq hn hn' hr hagree hc
  have hros : Polarisation.RosatiCompatible X.f X.L X.pol act act_over star :=
    Polarisation.RosatiCompatible.of_forall_away_of_isInvertible X.f X.L r hr (fun i => (Xl i).A) (fun i => (Xl i).f) c
      hpb (fun i => (Xl i).L) hmul act act_over star (fun i => (wl i).act)
      (fun i => (wl i).act_over) hact X.pol X.pol_isInvertible
      (fun i => WeilModuliU5Proofs.rosatiCompatible_of_iso (Xl i).L (wl i).act (wl i).act_over star
        (hpol i).some.symm (wl i).rosati)
  have hsym : Polarisation.IsSymmetric X.f X.L X.pol :=
    Polarisation.IsSymmetric.of_forall_away X.f X.L r hr (fun i => (Xl i).A) (fun i => (Xl i).f) c hpb
      (fun i => (Xl i).L) hmul X.pol
      (fun i => WeilModuliU5Proofs.isSymmetric_of_iso (Xl i).L (hpol i).some.symm (wl i).symmetric)
  let w : WeilStructure O star sig X :=
    { act := act
      act_over := act_over
      act_hom := act_hom_of_charts hr hc act act_over hact
      act_one := act_one_of_charts hr hc act hact
      act_mul := act_mul_of_charts hr hc act hact
      act_add := act_add_of_charts hr hc act act_over hact
      act_trace := act_trace_of_charts hr hc act act_over hact
      rosati := hros
      symmetric := hsym }
  exact ⟨w, fun i => ⟨c i, hc i, fun x => hact i x⟩⟩

end HodgeLean.Foundations.Library.Families.WeilModuliU6aDescentProofs

end
