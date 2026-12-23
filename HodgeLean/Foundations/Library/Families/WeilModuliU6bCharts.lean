/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_CerednikDrinfeld_QM_exists_schemeHomOver_forall_comp_eq_ptZ_comp_openImmersion_of_affineCharts_satisfying.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_CerednikDrinfeld_QM_ptQ_surjective_and_iso_of_ptQ_eq_of_affineCharts_of_isMaximalOrder_of_isUnit_two_satisfying.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_CerednikDrinfeld_QM_exists_transition_isPullback_of_represents_qmStructure_affineOpens_satisfying.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Definitions/Def_AlgebraicGeometry_PolarisedAbelianScheme.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU6aTransitionProofs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Spec_exists_forall_map_comp_eq_of_functorial_family_of_span_eq_top

@[expose] public section

/-! # U6b (W3a): the point map of the glued moduli of Weil pairs, chart steps

Steps of the U6b body (`WeilModuliU6bProofs.lean`, statement `WeilModuli.weilPair_exists_isFineModuli_of_finiteType`
in `WeilModuliU6b.lean`). Let `M` be a fine moduli scheme of FLT's `Satisfying` objects with chart objects
`XU U` over its affine opens, `ζ U : Z U ⟶ Spec Γ(M, U)` representing Weil structures on base changes of `XU U`, and
`f : M₁ ⟶ M` the scheme glued from the `Z U` (open immersions `ι U`, cartesian over `U ⟶ M`). These steps build the
point map of `M₁` on Weil pairs and prove that it respects isomorphisms and base change. They adapt FLT's
(anthropics/fermats-last-theorem at 6e837e75) Sol files of
`CerednikDrinfeld.QM.exists_schemeHomOver_forall_comp_eq_ptZ_comp_openImmersion_of_affineCharts_satisfying` and
`CerednikDrinfeld.QM.ptQ_eq_of_iso_and_ptQ_eq_comp_of_isPullback_of_affineCharts_satisfying` from `QMStructure` to W1's
`WeilStructure` and from QM objects to Weil pairs (`WeilPair`, whose underlying object already satisfies `Q`, so FLT's
hypothesis `hQ : QMStructure → Q` is not needed).

Two differences from the QM nodes: a Weil isomorphism gives FLT's `PolarisedAbelianScheme.Iso` directly
(`polarisedIso_of_iso`), but a Weil base change keeps the polarisation only locally on the base, so the base-change
clause (`ptK_pullback`) passes through an FLT base change of the source and the isomorphism clause (`ptK_iso`). -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU6bCharts

/-! ## Generic steps -/

/-- U6b step: `Spec` of the ring map underlying a morphism of affine schemes is that morphism.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_CerednikDrinfeld_QM_exists_schemeHomOver_forall_comp_eq_ptZ_comp_openImmersion_of_affineCharts_satisfying.lean`,
its lemma `PQH_E.specMap_specHom` (checked against source); Mathlib `AlgebraicGeometry.Spec.map_preimage`. -/
theorem specMap_preimage_hom {A B : CommRingCat.{0}} (l : Spec A ⟶ Spec B) :
    Spec.map (CommRingCat.ofHom (Spec.preimage l).hom) = l := by
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]

/-- U6b step: `Spec Γ(M, U) ⟶ M` is an open immersion, for `U` given as an element of `M.affineOpens` (instance search
does not see through the membership `U.2`).
Source: Mathlib `AlgebraicGeometry.IsAffineOpen.isOpenImmersion_fromSpec` (checked against Mathlib source). -/
theorem isOpenImmersion_fromSpec {M : Scheme.{0}} (U : M.affineOpens) : IsOpenImmersion U.2.fromSpec :=
  U.2.isOpenImmersion_fromSpec

/-- U6b step: a ring map out of `Γ(M, U)` is determined by `Spec` of it followed by `U ⟶ M`.
Source: FLT at 6e837e75,
`P2M/Sol/S_CerednikDrinfeld_QM_ptQ_surjective_and_iso_of_ptQ_eq_of_affineCharts_of_isMaximalOrder_of_isUnit_two_satisfying.lean`,
the step `φ_unique` (checked against source). -/
theorem ringHom_eq_of_specMap_comp_fromSpec {M : Scheme.{0}} (U : M.affineOpens) {T : Type} [CommRing T]
    (φ₁ φ₂ : Γ(M, U) →+* T)
    (h : Spec.map (CommRingCat.ofHom φ₁) ≫ U.2.fromSpec = Spec.map (CommRingCat.ofHom φ₂) ≫ U.2.fromSpec) :
    φ₁ = φ₂ := by
  have := isOpenImmersion_fromSpec U
  have h' : Spec.map (CommRingCat.ofHom φ₁) = Spec.map (CommRingCat.ofHom φ₂) := by rwa [cancel_mono] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h')

/-- U6b step: the charts `Spec S'` along which a point `p : Spec S ⟶ M` lands in one affine open of `M`.
Source: FLT at 6e837e75, the Sol file of
`CerednikDrinfeld.QM.exists_schemeHomOver_forall_comp_eq_ptZ_comp_openImmersion_of_affineCharts_satisfying`, the
predicate `adm` (checked against source). -/
def IsChartAdmissible {M : Scheme.{0}} {S : Type} [CommRing S] (p : Spec (CommRingCat.of S) ⟶ M)
    (S' : Type) [CommRing S'] (ψ : S →+* S') : Prop :=
  ∃ U : M.affineOpens, Set.range (Spec.map (CommRingCat.ofHom ψ) ≫ p).base ⊆ (U : Set M)

/-- U6b step: admissible charts are stable under further ring maps.
Source: FLT at 6e837e75, the Sol file of
`CerednikDrinfeld.QM.exists_schemeHomOver_forall_comp_eq_ptZ_comp_openImmersion_of_affineCharts_satisfying`, the step
`hadm` (checked against source). -/
theorem IsChartAdmissible.comp {M : Scheme.{0}} {S : Type} [CommRing S] (p : Spec (CommRingCat.of S) ⟶ M)
    (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S →+* S') (χ : S' →+* S'')
    (h : IsChartAdmissible p S' ψ) : IsChartAdmissible p S'' (χ.comp ψ) := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact hU ⟨(Spec.map (CommRingCat.ofHom χ)).base y, rfl⟩

/-- U6b step: the elements `r` with `Spec S[1/r]` admissible generate the unit ideal.
Source: FLT at 6e837e75, the Sol file of
`CerednikDrinfeld.QM.exists_schemeHomOver_forall_comp_eq_ptZ_comp_openImmersion_of_affineCharts_satisfying`, the step
`hR` (checked against source). -/
theorem span_isChartAdmissible_eq_top {M : Scheme.{0}} {S : Type} [CommRing S] (p : Spec (CommRingCat.of S) ⟶ M) :
    Ideal.span {r : S | IsChartAdmissible p (Localization.Away r) (algebraMap S (Localization.Away r))} = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪, hR𝔪⟩ := Ideal.exists_le_maximal _ hne
  let x : ↥(Spec (CommRingCat.of S)) := ⟨𝔪, h𝔪.isPrime⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    M.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p.base x)) isOpen_univ
  have hopen : IsOpen (p.base ⁻¹' (U : Set M)) := U.isOpen.preimage p.base.hom.continuous
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hxr, hrU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open (show x ∈ p.base ⁻¹' (U : Set M) from hxU) hopen
  have hrR : IsChartAdmissible p (Localization.Away r) (algebraMap S (Localization.Away r)) := by
    refine ⟨⟨U, hU⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    apply hrU
    change (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))).base y ∈
      ((PrimeSpectrum.basicOpen r : TopologicalSpace.Opens (PrimeSpectrum S)) : Set (PrimeSpectrum S))
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
    exact ⟨y, rfl⟩
  exact hxr (hR𝔪 (Ideal.subset_span hrR))

section Weil

variable {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}

/-- U6b step: base changes of Weil structures compose.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.IsPullback.trans` (adapted from `QMStructure` to
`WeilStructure`; checked against source). -/
theorem isPullback_trans {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] {φ : S →+* S'} {ψ : S' →+* S''}
    {X : PolarisedAbelianScheme g d n S} {X' : PolarisedAbelianScheme g d n S'}
    {X'' : PolarisedAbelianScheme g d n S''} {w : WeilStructure O star sig X} {w' : WeilStructure O star sig X'}
    {w'' : WeilStructure O star sig X''} (h : WeilStructure.IsPullback φ w w')
    (h' : WeilStructure.IsPullback ψ w' w'') : WeilStructure.IsPullback (ψ.comp φ) w w'' := by
  obtain ⟨c, hc, hact⟩ := h
  obtain ⟨c', hc', hact'⟩ := h'
  refine ⟨c' ≫ c, (hc.comp hc').congr_base (WeilModuliU5Proofs.spec_map_comp φ ψ).symm, fun x => ?_⟩
  rw [← Category.assoc, hact', Category.assoc c' (w'.act x), hact, Category.assoc]

/-- U6b step: an isomorphism of Weil structures is an isomorphism of the underlying FLT polarised abelian schemes.
Source: FLT at 6e837e75, Def. `PolarisedAbelianScheme.Iso` (`Definitions/Def_AlgebraicGeometry_PolarisedAbelianScheme.lean`)
and the QM nodes' projection of `QMStructure.Iso` to it (checked against source). -/
theorem polarisedIso_of_iso {S : Type} [CommRing S] {X X' : PolarisedAbelianScheme g d n S}
    {w : WeilStructure O star sig X} {w' : WeilStructure O star sig X'} (h : WeilStructure.Iso w w') :
    PolarisedAbelianScheme.Iso X X' := by
  obtain ⟨e, ⟨hc, hmul, hP, hpol⟩, -⟩ := h
  have he : e.hom ≫ X'.f = X.f := by rw [hc.w, Category.comp_id]
  refine ⟨e, he, fun t x y => ?_, fun i => ?_, hpol⟩
  · refine (hmul t x y).trans ?_
    exact WeilModuliU6aDescentProofs.mul_coe_congr X'.L (Category.comp_id t) rfl rfl
  · rw [hP i, Category.id_comp]

/-! ## The chart points -/

variable {𝒪 : Type} [CommRing 𝒪] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
  {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
  {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
    PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}

/-- U6b step: over an admissible chart `ψ : S →+* S'` (the point of `u` lands in the affine open `U`), the base
change of `u` is isomorphic to a base change of the chart object `XU`.
Source: FLT at 6e837e75, the Sol file of
`CerednikDrinfeld.QM.exists_schemeHomOver_forall_comp_eq_ptZ_comp_openImmersion_of_affineCharts_satisfying`, lemma
`PQH.exists_ringHom_isPullback_qmStructure_iso_of_specMap_comp_pt_factors_satisfying` (adapted from `QMStructure` to
`WeilStructure` and Weil pairs, with U6a's `exists_iso_of_polarisedAbelianScheme_iso`; checked against source). -/
theorem exists_ringHom_isPullback_iso_of_range_subset
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (hQbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (X : PolarisedAbelianScheme g d n S) (X' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ X X' → Q S X → Q S' X')
    (U : M.affineOpens) (XU : PolarisedAbelianScheme g d n Γ(M, U)) (hQU : Q Γ(M, U) XU)
    (hXU : (pt Γ(M, U) (U.2.fromSpec ≫ πM) ⟨XU, hQU⟩).1 = U.2.fromSpec)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (u : WeilPair O star sig g d n Q S) (S' : Type) [CommRing S'] (ψ : S →+* S')
    (hψ : Set.range (Spec.map (CommRingCat.ofHom ψ) ≫ (pt S s u.1).1).base ⊆ (U : Set M)) :
    ∃ (φ : Γ(M, U) →+* S')
      (_ : Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S s u.1).1)
      (X' : PolarisedAbelianScheme g d n S') (t' : WeilStructure O star sig X')
      (_ : PolarisedAbelianScheme.IsPullback ψ u.1.val X') (_ : WeilStructure.IsPullback ψ u.2 t')
      (X'' : PolarisedAbelianScheme g d n S') (_ : PolarisedAbelianScheme.IsPullback φ XU X'')
      (t'' : WeilStructure O star sig X''), WeilStructure.Iso t' t'' := by
  obtain ⟨l, hl⟩ : ∃ l : Spec (CommRingCat.of S') ⟶ Spec Γ(M, U),
      l ≫ U.2.fromSpec = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S s u.1).1 :=
    have := isOpenImmersion_fromSpec U
    ⟨IsOpenImmersion.lift U.2.fromSpec (Spec.map (CommRingCat.ofHom ψ) ≫ (pt S s u.1).1)
      (by rw [U.2.range_fromSpec]; exact hψ), IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Γ(M, U) →+* S',
      Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S s u.1).1 :=
    ⟨(Spec.preimage l).hom, by rw [specMap_preimage_hom]; exact hl⟩
  obtain ⟨X', hX'⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback ψ u.1.val
  obtain ⟨t', ht'⟩ := WeilStructure.exists_isPullback ψ hX' u.2
  obtain ⟨X'', hX''⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback φ XU
  have hs : Spec.map (CommRingCat.ofHom φ) ≫ (U.2.fromSpec ≫ πM) = Spec.map (CommRingCat.ofHom ψ) ≫ s := by
    rw [← Category.assoc, hφ, Category.assoc, (pt S s u.1).2]
  have h1 := hM.pt_pullback S S' ψ s (Spec.map (CommRingCat.ofHom ψ) ≫ s) rfl u.1
    ⟨X', hQbc _ _ ψ u.1.val X' hX' u.1.prop⟩ hX'
  have h2 := hM.pt_pullback Γ(M, U) S' φ (U.2.fromSpec ≫ πM) (Spec.map (CommRingCat.ofHom ψ) ≫ s) hs ⟨XU, hQU⟩
    ⟨X'', hQbc _ _ φ XU X'' hX'' hQU⟩ hX''
  rw [hXU, hφ] at h2
  have hiso : PolarisedAbelianScheme.Iso X' X'' :=
    hM.pt_injective S' (Spec.map (CommRingCat.ofHom ψ) ≫ s) ⟨X', hQbc _ _ ψ u.1.val X' hX' u.1.prop⟩
      ⟨X'', hQbc _ _ φ XU X'' hX'' hQU⟩ (Subtype.ext (h1.trans h2.symm))
  obtain ⟨t'', htt⟩ := WeilModuliU6aTransitionProofs.exists_iso_of_polarisedAbelianScheme_iso hiso t'
  exact ⟨φ, hφ, X', t', hX', ht', X'', hX'', t'', htt⟩

variable {M₁ : Scheme.{0}} {Z : M.affineOpens → Scheme.{0}} {ζ : ∀ U : M.affineOpens, Z U ⟶ Spec (CommRingCat.of Γ(M, U))}

/-- U6b step: chart points of isomorphic Weil structures over two affine opens agree in the glued scheme.
Source: FLT at 6e837e75, the Sol file of
`CerednikDrinfeld.QM.exists_schemeHomOver_forall_comp_eq_ptZ_comp_openImmersion_of_affineCharts_satisfying`, lemma
`PQH9.ptZ_comp_openImmersion_eq_of_iso_of_iso_satisfying` (adapted from `QMStructure` to `WeilStructure`; checked
against source). -/
theorem ptZ_comp_eq_of_iso
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (hQbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (X : PolarisedAbelianScheme g d n S) (X' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ X X' → Q S X → Q S' X')
    (hsep : ∀ U V : M.affineOpens, IsAffineOpen ((U : M.Opens) ⊓ (V : M.Opens)))
    (XU : ∀ U : M.affineOpens, PolarisedAbelianScheme g d n Γ(M, U))
    (hQU : ∀ U : M.affineOpens, Q Γ(M, U) (XU U))
    (hXU : ∀ U : M.affineOpens, (pt Γ(M, U) (U.2.fromSpec ≫ πM) ⟨XU U, hQU U⟩).1 = U.2.fromSpec)
    (ι : ∀ U : M.affineOpens, Z U ⟶ M₁)
    (ptZ : ∀ (U : M.affineOpens) (T : Type) [CommRing T] (φ : Γ(M, U) →+* T)
      (X' : PolarisedAbelianScheme g d n T), PolarisedAbelianScheme.IsPullback φ (XU U) X' →
        WeilStructure O star sig X' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U))
    (hcompat : ∀ (U V : M.affineOpens) (hVU : (V : M.Opens) ≤ (U : M.Opens)) (T : Type) [CommRing T]
      (φ : Γ(M, V) →+* T) (X' X'' : PolarisedAbelianScheme g d n T)
      (hX' : PolarisedAbelianScheme.IsPullback φ (XU V) X')
      (hX'' : PolarisedAbelianScheme.IsPullback (φ.comp (M.presheaf.map (homOfLE hVU).op).hom) (XU U) X'')
      (s' : WeilStructure O star sig X') (s'' : WeilStructure O star sig X''), WeilStructure.Iso s' s'' →
        (ptZ V T φ X' hX' s').1 ≫ ι V =
          (ptZ U T (φ.comp (M.presheaf.map (homOfLE hVU).op).hom) X'' hX'' s'').1 ≫ ι U)
    (S' : Type) [CommRing S'] (p : Spec (CommRingCat.of S') ⟶ M)
    (U₁ U₂ : M.affineOpens) (φ₁ : Γ(M, U₁) →+* S') (φ₂ : Γ(M, U₂) →+* S')
    (hφ₁ : Spec.map (CommRingCat.ofHom φ₁) ≫ U₁.2.fromSpec = p)
    (hφ₂ : Spec.map (CommRingCat.ofHom φ₂) ≫ U₂.2.fromSpec = p)
    (X₁ X₂ : PolarisedAbelianScheme g d n S')
    (hX₁ : PolarisedAbelianScheme.IsPullback φ₁ (XU U₁) X₁) (hX₂ : PolarisedAbelianScheme.IsPullback φ₂ (XU U₂) X₂)
    (t₁ : WeilStructure O star sig X₁) (t₂ : WeilStructure O star sig X₂) (h₁₂ : WeilStructure.Iso t₁ t₂) :
    (ptZ U₁ S' φ₁ X₁ hX₁ t₁).1 ≫ ι U₁ = (ptZ U₂ S' φ₂ X₂ hX₂ t₂).1 ≫ ι U₂ := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : M.affineOpens, (W : M.Opens) = (U₁ : M.Opens) ⊓ (U₂ : M.Opens) :=
    ⟨⟨(U₁ : M.Opens) ⊓ (U₂ : M.Opens), hsep U₁ U₂⟩, rfl⟩
  have hW₁ : (W : M.Opens) ≤ (U₁ : M.Opens) := by rw [hW]; exact inf_le_left
  have hW₂ : (W : M.Opens) ≤ (U₂ : M.Opens) := by rw [hW]; exact inf_le_right
  have hr₁ : Set.range p.base ⊆ (U₁ : Set M) := by
    rw [← hφ₁]; rintro _ ⟨y, rfl⟩; exact U₁.2.range_fromSpec.subset ⟨_, rfl⟩
  have hr₂ : Set.range p.base ⊆ (U₂ : Set M) := by
    rw [← hφ₂]; rintro _ ⟨y, rfl⟩; exact U₂.2.range_fromSpec.subset ⟨_, rfl⟩
  have hrW : Set.range p.base ⊆ Set.range W.2.fromSpec.base := by
    rw [W.2.range_fromSpec, hW]
    exact fun x hx => ⟨hr₁ hx, hr₂ hx⟩
  obtain ⟨φW, hφW⟩ : ∃ φW : Γ(M, W) →+* S', Spec.map (CommRingCat.ofHom φW) ≫ W.2.fromSpec = p := by
    have := isOpenImmersion_fromSpec W
    refine ⟨(Spec.preimage (IsOpenImmersion.lift W.2.fromSpec p hrW)).hom, ?_⟩
    rw [specMap_preimage_hom, IsOpenImmersion.lift_fac]
  have key : ∀ (U : M.affineOpens) (hWU : (W : M.Opens) ≤ (U : M.Opens)) (φ : Γ(M, U) →+* S'),
      Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec = p →
      φ = φW.comp (M.presheaf.map (homOfLE hWU).op).hom := by
    intro U hWU φ hφ
    refine ringHom_eq_of_specMap_comp_fromSpec U _ _ ?_
    rw [hφ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
      U.2.map_fromSpec W.2 (homOfLE hWU).op, hφW]
  obtain rfl := key U₁ hW₁ φ₁ hφ₁
  obtain rfl := key U₂ hW₂ φ₂ hφ₂
  obtain ⟨XW, hXW⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback φW (XU W)
  have hs₁ : Spec.map (CommRingCat.ofHom (φW.comp (M.presheaf.map (homOfLE hW₁).op).hom)) ≫
      (U₁.2.fromSpec ≫ πM) = p ≫ πM := by rw [← Category.assoc, hφ₁]
  have hsW : Spec.map (CommRingCat.ofHom φW) ≫ (W.2.fromSpec ≫ πM) = p ≫ πM := by rw [← Category.assoc, hφW]
  have hpt₁ := hM.pt_pullback _ S' _ (U₁.2.fromSpec ≫ πM) (p ≫ πM) hs₁ ⟨XU U₁, hQU U₁⟩
    ⟨X₁, hQbc _ _ _ (XU U₁) X₁ hX₁ (hQU U₁)⟩ hX₁
  have hptW := hM.pt_pullback _ S' _ (W.2.fromSpec ≫ πM) (p ≫ πM) hsW ⟨XU W, hQU W⟩
    ⟨XW, hQbc _ _ _ (XU W) XW hXW (hQU W)⟩ hXW
  rw [hXU U₁, hφ₁] at hpt₁
  rw [hXU W, hφW] at hptW
  have hisoX : PolarisedAbelianScheme.Iso X₁ XW :=
    hM.pt_injective S' (p ≫ πM) ⟨X₁, hQbc _ _ _ (XU U₁) X₁ hX₁ (hQU U₁)⟩
      ⟨XW, hQbc _ _ _ (XU W) XW hXW (hQU W)⟩ (Subtype.ext (hpt₁.trans hptW.symm))
  obtain ⟨tW, htW⟩ := WeilModuliU6aTransitionProofs.exists_iso_of_polarisedAbelianScheme_iso hisoX t₁
  have hW1 : WeilStructure.Iso tW t₁ := WeilModuliU6aTransitionProofs.iso_symm htW
  have hW2 : WeilStructure.Iso tW t₂ := WeilModuliU6aTransitionProofs.iso_trans hW1 h₁₂
  have e₁ := hcompat U₁ W hW₁ S' φW XW X₁ hXW hX₁ tW t₁ hW1
  have e₂ := hcompat U₂ W hW₂ S' φW XW X₂ hXW hX₂ tW t₂ hW2
  exact e₁.symm.trans e₂

/-- U6b step: `v : Spec S' ⟶ M₁` is the chart answer for the Weil pair `u` along `ψ : S →+* S'`: the point of `u`
followed by `ψ` factors through an affine open `U` by `φ`, and `v` is the point in `Z U` of a Weil structure on a base
change of `XU U` isomorphic to the base change of `u`.
Source: FLT at 6e837e75, the Sol file of
`CerednikDrinfeld.QM.exists_schemeHomOver_forall_comp_eq_ptZ_comp_openImmersion_of_affineCharts_satisfying`, the
predicate `C7R4.IsChartAnswer` (adapted from `QMStructure` to `WeilStructure` and Weil pairs; checked against
source). -/
def IsChartAnswer (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM)
    (XU : ∀ U : M.affineOpens, PolarisedAbelianScheme g d n Γ(M, U))
    (ι : ∀ U : M.affineOpens, Z U ⟶ M₁)
    (ptZ : ∀ (U : M.affineOpens) (T : Type) [CommRing T] (φ : Γ(M, U) →+* T)
      (X' : PolarisedAbelianScheme g d n T), PolarisedAbelianScheme.IsPullback φ (XU U) X' →
        WeilStructure O star sig X' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U))
    {S : Type} [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (u : WeilPair O star sig g d n Q S) (S' : Type) [CommRing S'] (ψ : S →+* S')
    (v : Spec (CommRingCat.of S') ⟶ M₁) : Prop :=
  ∃ (U : M.affineOpens) (φ : Γ(M, U) →+* S')
    (_ : Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S s u.1).1)
    (X' : PolarisedAbelianScheme g d n S') (t' : WeilStructure O star sig X')
    (_ : PolarisedAbelianScheme.IsPullback ψ u.1.val X') (_ : WeilStructure.IsPullback ψ u.2 t')
    (X'' : PolarisedAbelianScheme g d n S') (hX'' : PolarisedAbelianScheme.IsPullback φ (XU U) X'')
    (t'' : WeilStructure O star sig X'') (_ : WeilStructure.Iso t' t''),
    v = (ptZ U S' φ X'' hX'' t'').1 ≫ ι U

/-- U6b step: the chart values glue to a point of `M₁` over the point of `M`, the unique point restricting to every
chart answer.
Source: FLT at 6e837e75, the Sol files of
`CerednikDrinfeld.QM.exists_schemeHomOver_forall_comp_eq_ptZ_comp_openImmersion_of_affineCharts_satisfying` (steps `F1`,
`F2`, `F3`, `hover`) and `CerednikDrinfeld.QM.ptQ_eq_of_iso_and_ptQ_eq_comp_of_isPullback_of_affineCharts_satisfying`
(lemma `C7R4.locality`), through FLT's ported Thm.
`AlgebraicGeometry.Spec.exists_forall_map_comp_eq_of_functorial_family_of_span_eq_top` (adapted from `QMStructure` to
`WeilStructure` and Weil pairs; checked against source). -/
theorem exists_chartPoint
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (hQbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (X : PolarisedAbelianScheme g d n S) (X' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ X X' → Q S X → Q S' X')
    (hsep : ∀ U V : M.affineOpens, IsAffineOpen ((U : M.Opens) ⊓ (V : M.Opens)))
    (f : M₁ ⟶ M)
    (XU : ∀ U : M.affineOpens, PolarisedAbelianScheme g d n Γ(M, U))
    (hQU : ∀ U : M.affineOpens, Q Γ(M, U) (XU U))
    (hXU : ∀ U : M.affineOpens, (pt Γ(M, U) (U.2.fromSpec ≫ πM) ⟨XU U, hQU U⟩).1 = U.2.fromSpec)
    (ι : ∀ U : M.affineOpens, Z U ⟶ M₁)
    (hsq : ∀ U : M.affineOpens, IsPullback (ι U) (ζ U) f U.2.fromSpec)
    (ptZ : ∀ (U : M.affineOpens) (T : Type) [CommRing T] (φ : Γ(M, U) →+* T)
      (X' : PolarisedAbelianScheme g d n T), PolarisedAbelianScheme.IsPullback φ (XU U) X' →
        WeilStructure O star sig X' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U))
    (hrep : ∀ U : M.affineOpens, WeilStructure.Represents O star sig (XU U) (ζ U) (ptZ U))
    (hcompat : ∀ (U V : M.affineOpens) (hVU : (V : M.Opens) ≤ (U : M.Opens)) (T : Type) [CommRing T]
      (φ : Γ(M, V) →+* T) (X' X'' : PolarisedAbelianScheme g d n T)
      (hX' : PolarisedAbelianScheme.IsPullback φ (XU V) X')
      (hX'' : PolarisedAbelianScheme.IsPullback (φ.comp (M.presheaf.map (homOfLE hVU).op).hom) (XU U) X'')
      (s' : WeilStructure O star sig X') (s'' : WeilStructure O star sig X''), WeilStructure.Iso s' s'' →
        (ptZ V T φ X' hX' s').1 ≫ ι V =
          (ptZ U T (φ.comp (M.presheaf.map (homOfLE hVU).op).hom) X'' hX'' s'').1 ≫ ι U)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (u : WeilPair O star sig g d n Q S) :
    ∃ q₀ : Spec (CommRingCat.of S) ⟶ M₁, q₀ ≫ f = (pt S s u.1).1 ∧
      (∀ (S' : Type) [CommRing S'] (ψ : S →+* S') (v : Spec (CommRingCat.of S') ⟶ M₁),
        IsChartAnswer pt XU ι ptZ s u S' ψ v → Spec.map (CommRingCat.ofHom ψ) ≫ q₀ = v) ∧
      ∀ q' : Spec (CommRingCat.of S) ⟶ M₁,
        (∀ (S' : Type) [CommRing S'] (ψ : S →+* S') (v : Spec (CommRingCat.of S') ⟶ M₁),
          IsChartAnswer pt XU ι ptZ s u S' ψ v → Spec.map (CommRingCat.ofHom ψ) ≫ q' = v) → q' = q₀ := by
  classical
  have F2 : ∀ (S' : Type) [CommRing S'] (ψ : S →+* S') (v₁ v₂ : Spec (CommRingCat.of S') ⟶ M₁),
      IsChartAnswer pt XU ι ptZ s u S' ψ v₁ → IsChartAnswer pt XU ι ptZ s u S' ψ v₂ → v₁ = v₂ := by
    intro S' _ ψ v₁ v₂ h₁ h₂
    obtain ⟨U₁, φ₁, hφ₁, X'₁, t'₁, hX'₁, ht'₁, X''₁, hX''₁, t''₁, hi₁, rfl⟩ := h₁
    obtain ⟨U₂, φ₂, hφ₂, X'₂, t'₂, hX'₂, ht'₂, X''₂, hX''₂, t''₂, hi₂, rfl⟩ := h₂
    have h12 : WeilStructure.Iso t''₁ t''₂ :=
      WeilModuliU6aTransitionProofs.iso_trans (WeilModuliU6aTransitionProofs.iso_symm hi₁)
        (WeilModuliU6aTransitionProofs.iso_trans
          (WeilModuliU6aTransitionProofs.iso_of_isPullback_of_isPullback ψ
            (WeilModuliU6aTransitionProofs.iso_refl u.2) ht'₁ ht'₂) hi₂)
    exact ptZ_comp_eq_of_iso hM hQbc hsep XU hQU hXU ι ptZ hcompat S'
      (Spec.map (CommRingCat.ofHom ψ) ≫ (pt S s u.1).1) U₁ U₂ φ₁ φ₂ hφ₁ hφ₂ X''₁ X''₂ hX''₁ hX''₂ t''₁ t''₂ h12
  have F1 : ∀ (S' : Type) [CommRing S'] (ψ : S →+* S'), IsChartAdmissible (pt S s u.1).1 S' ψ →
      ∃ v, IsChartAnswer pt XU ι ptZ s u S' ψ v := by
    intro S' _ ψ hψ
    obtain ⟨U, hU⟩ := hψ
    obtain ⟨φ, hφ, X', t', hX', ht', X'', hX'', t'', hi⟩ :=
      exists_ringHom_isPullback_iso_of_range_subset hM hQbc U (XU U) (hQU U) (hXU U) S s u S' ψ hU
    exact ⟨_, U, φ, hφ, X', t', hX', ht', X'', hX'', t'', hi, rfl⟩
  have F3 : ∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S →+* S') (χ : S' →+* S'')
      (v : Spec (CommRingCat.of S') ⟶ M₁), IsChartAnswer pt XU ι ptZ s u S' ψ v →
      IsChartAnswer pt XU ι ptZ s u S'' (χ.comp ψ) (Spec.map (CommRingCat.ofHom χ) ≫ v) := by
    intro S' S'' _ _ ψ χ v h
    obtain ⟨U, φ, hφ, X', t', hX', ht', X'', hX'', t'', hi, rfl⟩ := h
    obtain ⟨X'c, hX'c⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback χ X'
    obtain ⟨t'c, ht'c⟩ := WeilStructure.exists_isPullback χ hX'c t'
    obtain ⟨X''c, hX''c⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback χ X''
    obtain ⟨t''c, ht''c⟩ := WeilStructure.exists_isPullback χ hX''c t''
    have hX''cc : PolarisedAbelianScheme.IsPullback (χ.comp φ) (XU U) X''c :=
      AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans φ χ (XU U) X'' X''c hX'' hX''c
    refine ⟨U, χ.comp φ, ?_, X'c, t'c,
      AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans ψ χ u.1.val X' X'c hX' hX'c,
      isPullback_trans ht' ht'c, X''c, hX''cc, t''c,
      WeilModuliU6aTransitionProofs.iso_of_isPullback_of_isPullback χ hi ht'c ht''c, ?_⟩
    · rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hφ, CommRingCat.ofHom_comp, Spec.map_comp,
        Category.assoc]
    · have hn := (hrep U).nat S' S'' φ (χ.comp φ) χ rfl X'' X''c hX'' hX''cc t'' t''c ht''c
      rw [← Category.assoc, ← hn]
  let z : ∀ (S' : Type) [CommRing S'] (ψ : S →+* S'), IsChartAdmissible (pt S s u.1).1 S' ψ →
      (Spec (CommRingCat.of S') ⟶ M₁) :=
    fun S' _ ψ h => (F1 S' ψ h).choose
  have hzspec : ∀ (S' : Type) [CommRing S'] (ψ : S →+* S') (h : IsChartAdmissible (pt S s u.1).1 S' ψ),
      IsChartAnswer pt XU ι ptZ s u S' ψ (z S' ψ h) :=
    fun S' _ ψ h => (F1 S' ψ h).choose_spec
  have hz : ∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S →+* S')
      (hψ : IsChartAdmissible (pt S s u.1).1 S' ψ) (χ : S' →+* S'')
      (hχ : IsChartAdmissible (pt S s u.1).1 S'' (χ.comp ψ)),
      z S'' (χ.comp ψ) hχ = Spec.map (CommRingCat.ofHom χ) ≫ z S' ψ hψ :=
    fun S' S'' _ _ ψ hψ χ hχ => F2 S'' (χ.comp ψ) _ _ (hzspec S'' _ hχ) (F3 S' S'' ψ χ _ (hzspec S' ψ hψ))
  obtain ⟨q₀, hq₀, huniq⟩ :=
    AlgebraicGeometry.Spec.exists_forall_map_comp_eq_of_functorial_family_of_span_eq_top
      (IsChartAdmissible (pt S s u.1).1) (IsChartAdmissible.comp (pt S s u.1).1) z hz
      {r : S | IsChartAdmissible (pt S s u.1).1 (Localization.Away r) (algebraMap S (Localization.Away r))}
      (span_isChartAdmissible_eq_top (pt S s u.1).1) (fun r hr => hr)
  have hA : ∀ (S' : Type) [CommRing S'] (ψ : S →+* S') (v : Spec (CommRingCat.of S') ⟶ M₁),
      IsChartAnswer pt XU ι ptZ s u S' ψ v → Spec.map (CommRingCat.ofHom ψ) ≫ q₀ = v := by
    intro S' _ ψ v hv
    have hψ : IsChartAdmissible (pt S s u.1).1 S' ψ := by
      obtain ⟨U, φ, hφ, -⟩ := hv
      refine ⟨U, ?_⟩
      rw [← hφ]
      rintro _ ⟨y, rfl⟩
      exact U.2.range_fromSpec.subset ⟨_, rfl⟩
    rw [hq₀ S' ψ hψ]
    exact F2 S' ψ _ _ (hzspec S' ψ hψ) hv
  have hover : q₀ ≫ f = (pt S s u.1).1 := by
    obtain ⟨qM, -, huniqM⟩ :=
      AlgebraicGeometry.Spec.exists_forall_map_comp_eq_of_functorial_family_of_span_eq_top (Y := M)
        (IsChartAdmissible (pt S s u.1).1) (IsChartAdmissible.comp (pt S s u.1).1)
        (fun S' _ ψ _ => Spec.map (CommRingCat.ofHom ψ) ≫ (pt S s u.1).1)
        (fun S' S'' _ _ ψ _ χ _ => by simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc])
        {r : S | IsChartAdmissible (pt S s u.1).1 (Localization.Away r) (algebraMap S (Localization.Away r))}
        (span_isChartAdmissible_eq_top (pt S s u.1).1) (fun r hr => hr)
    have e1 : q₀ ≫ f = qM := huniqM _ fun r hr => by
      obtain ⟨U, φ, hφ, X', t', hX', ht', X'', hX'', t'', hi, hv⟩ := hzspec _ _ hr
      rw [← Category.assoc, hq₀ _ _ hr, hv, Category.assoc, (hsq U).w, ← Category.assoc,
        (ptZ U _ φ X'' hX'' t'').2, hφ]
    have e2 : (pt S s u.1).1 = qM := huniqM _ fun r hr => rfl
    rw [e1, ← e2]
  refine ⟨q₀, hover, hA, fun q' hq' => huniq q' fun r hr => ?_⟩
  exact hq' _ _ _ (hzspec _ _ hr)

end Weil

end HodgeLean.Foundations.Library.Families.WeilModuliU6bCharts

end
