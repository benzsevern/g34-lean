/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_CerednikDrinfeld_QM_ptQ_surjective_and_iso_of_ptQ_eq_of_affineCharts_of_isMaximalOrder_of_isUnit_two_satisfying.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_CerednikDrinfeld_QM_exists_transition_isPullback_of_represents_qmStructure_affineOpens_satisfying.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_iso_of_polarisedAbelianScheme_iso_of_forall_away_iso.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_CerednikDrinfeld_QM_exists_represents_qmStructure_pairs_of_satisfying_isFineModuli_of_qmStructure_of_isUnit_two_of_finiteType.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU6bCharts
public import HodgeLean.Foundations.Library.Families.WeilModuliU6aDescent
public import HodgeLean.Foundations.Library.Families.WeilModuliU6aTransition
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_hom_isPullback_opensInclusion_of_forall_affineOpens_isPullback

@[expose] public section

/-! # U6b (W3a): the fine moduli of Weil pairs over a finitely generated `ℤ`-algebra, the body

Proof of `WeilModuli.weilPair_exists_isFineModuli_of_finiteType` (`WeilModuliU6b.lean`). It adapts FLT's
`CerednikDrinfeld.QM.exists_represents_qmStructure_pairs_of_satisfying_isFineModuli_of_qmStructure_of_isUnit_two_of_finiteType`
(anthropics/fermats-last-theorem at 6e837e75, its `P2M/Sol` file) to W1's Weil pairs:

- chart objects `XU U` over the affine opens of `M₀` (from `pt_surjective`), W2 (`hW2`) on each chart, U6a's
  transition maps (`WeilModuli.weilStructure_exists_transition_affineOpens`) and FLT's ported Zariski gluing
  `Scheme.exists_hom_isPullback_opensInclusion_of_forall_affineOpens_isPullback` give `f : M₁ ⟶ M₀`;
- the point map and its isomorphism and base-change clauses come from the chart steps (`WeilModuliU6bCharts`);
- onto and injective up to isomorphism (FLT's
  `CerednikDrinfeld.QM.ptQ_surjective_and_iso_of_ptQ_eq_of_affineCharts_of_isMaximalOrder_of_isUnit_two_satisfying`,
  adapted here): local Weil structures glue by U6a's descent statement
  (`WeilModuli.weilStructure_exists_forall_isPullback_of_forall_away`), and local isomorphisms glue along the
  isomorphism of the underlying objects given by `M₀` (`iso_of_forall_away_iso`, by FLT's ported rigidity at level
  `n ≥ 3`; FLT's QM node `QMStructure.iso_of_polarisedAbelianScheme_iso_of_forall_away_iso` also moves a level point
  and a canonical polarisation, which a Weil structure does not have);
- `f` is finite because each `ζ U` is (`hP`).

FLT's conclusion also records that `M₁` is separated, quasi-compact, of finite presentation and quasi-projective;
the statement here asks only for the fine moduli, `IsFinite φ₀` and the compatibility of the point maps, so those
clauses (and the hypotheses only they use, `hqc`, `hAF`; also `hQiso`, which FLT's body does not use either) are not
needed here. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU6bProofs

/-! ## Covers of `Spec S` by basic opens -/

/-- U6b step: a point `p : Spec S ⟶ M` lands in affine opens of `M` over finitely many basic opens `D(r i)` covering
`Spec S`.
Source: FLT at 6e837e75, the Sol file of
`CerednikDrinfeld.QM.ptQ_surjective_and_iso_of_ptQ_eq_of_affineCharts_of_isMaximalOrder_of_isUnit_two_satisfying`,
lemma `T3R7B.exists_cover` (checked against source). -/
theorem exists_cover {M : Scheme.{0}} {S : Type} [CommRing S] (p : Spec (CommRingCat.of S) ⟶ M) :
    ∃ (k : ℕ) (r : Fin k → S), Ideal.span (Set.range r) = ⊤ ∧
      ∀ i, WeilModuliU6bCharts.IsChartAdmissible p (Localization.Away (r i))
        (algebraMap S (Localization.Away (r i))) := by
  classical
  have h1 : (1 : S) ∈ Ideal.span {r : S | WeilModuliU6bCharts.IsChartAdmissible p (Localization.Away r)
      (algebraMap S (Localization.Away r))} := by
    rw [WeilModuliU6bCharts.span_isChartAdmissible_eq_top p]; trivial
  obtain ⟨T, hTR, hT1⟩ := Submodule.mem_span_finite_of_mem_span h1
  refine ⟨T.card, fun i => (T.equivFin.symm i).1, ?_, fun i => hTR (T.equivFin.symm i).2⟩
  rw [Ideal.eq_top_iff_one]
  have : Set.range (fun i => ((T.equivFin.symm i).1 : S)) = (T : Set S) := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact (T.equivFin.symm i).2
    · intro hy; exact ⟨T.equivFin ⟨y, hy⟩, by simp⟩
  rw [this]; exact hT1

/-- U6b step: an integer that is a unit on every `S[1/r i]`, with the `r i` generating the unit ideal, is a unit
on `S`.
Source: FLT at 6e837e75, the Sol file of
`CerednikDrinfeld.QM.ptQ_surjective_and_iso_of_ptQ_eq_of_affineCharts_of_isMaximalOrder_of_isUnit_two_satisfying`,
lemma `T3R7B.isUnit_of_forall_away` (checked against source). -/
theorem isUnit_of_forall_away {S : Type} [CommRing S] {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (m : ℕ) (h : ∀ i, IsUnit ((m : ℕ) : Localization.Away (r i))) : IsUnit ((m : ℕ) : S) := by
  classical
  have hn : ∀ i, ∃ n : ℕ, r i ^ n ∈ Ideal.span ({(m : S)} : Set S) := by
    intro i
    have htop : (Ideal.span ({(m : S)} : Set S)).map (algebraMap S (Localization.Away (r i))) = ⊤ := by
      apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _)))
      simpa using h i
    have hnd : ¬ Disjoint (↑(Submonoid.powers (r i)) : Set S) (↑(Ideal.span ({(m : S)} : Set S))) := fun hd =>
      ((IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers (r i)) (Localization.Away (r i))
        (Ideal.span ({(m : S)} : Set S))).mpr hd) htop
    obtain ⟨y, ⟨n, rfl⟩, hy⟩ := Set.not_disjoint_iff.mp hnd
    exact ⟨n, hy⟩
  choose n hn using hn
  let N := Finset.univ.sup n
  have hle : Ideal.span ((fun x => x ^ N) '' Set.range r) ≤ Ideal.span ({(m : S)} : Set S) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hi : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hi
    change r i ^ N ∈ Ideal.span ({(m : S)} : Set S)
    rw [hc, pow_add]
    exact Ideal.mul_mem_right _ _ (hn i)
  rw [Ideal.span_pow_eq_top _ hr N, top_le_iff, Ideal.span_singleton_eq_top] at hle
  exact hle

/-- U6b step: two morphisms out of `Spec S` that agree on every `Spec S[1/r i]`, with the `r i` generating the unit
ideal, are equal.
Source: FLT at 6e837e75, the Sol file of
`CerednikDrinfeld.QM.ptQ_surjective_and_iso_of_ptQ_eq_of_affineCharts_of_isMaximalOrder_of_isUnit_two_satisfying`,
the steps `hcovS` and `𝒱.hom_ext` (checked against source); Mathlib `AlgebraicGeometry.Scheme.Cover.hom_ext`. -/
theorem hom_ext_of_away {S : Type} [CommRing S] {Y : Scheme.{0}} {k : ℕ} (r : Fin k → S)
    (hr : Ideal.span (Set.range r) = ⊤) (q q' : Spec (CommRingCat.of S) ⟶ Y)
    (h : ∀ i, Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ q =
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ q') : q = q' := by
  have hcov : ∀ x : ↥(Spec (CommRingCat.of S)), ∃ (i : Fin k) (y : ↥(Spec (CommRingCat.of (Localization.Away (r i))))),
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))).base y = x := by
    intro x
    obtain ⟨i, hmem⟩ := WeilModuliU6aDescentProofs.exists_mem_basicOpen r hr x
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (r i)) (r i)] at hmem
    obtain ⟨y, hy⟩ := hmem
    exact ⟨i, y, hy⟩
  let 𝒱 : (Spec (CommRingCat.of S)).OpenCover := Scheme.Cover.mkOfCovers (Fin k)
    (fun i => Spec (CommRingCat.of (Localization.Away (r i))))
    (fun i => Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))) hcov
    (fun i => IsOpenImmersion.of_isLocalization (S := Localization.Away (r i)) (r i))
  exact 𝒱.hom_ext _ _ fun (i : Fin k) => h i

section Weil

variable {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}

/-- U6b step: Weil structures on two objects that are isomorphic as FLT polarised abelian schemes, isomorphic over
the charts `Spec S[1/r i]` of a cover of `Spec S`, are isomorphic. The isomorphism is the given one: on each chart the
two base-change morphisms into `X'` agree by rigidity at level `n ≥ 3`, so it intertwines the two actions chart by
chart.
Source: FLT at 6e837e75, Thm. `PolarisedAbelianScheme.QMStructure.iso_of_polarisedAbelianScheme_iso_of_forall_away_iso`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_iso_of_polarisedAbelianScheme_iso_of_forall_away_iso.lean`;
adapted from `QMStructure` to `WeilStructure`: the step `star` is FLT's ported rigidity through
`SatisfyingUniversalFamily.isLocalPullbackHom_unique`, and the QM level point has no Weil counterpart; checked against
source). -/
theorem iso_of_forall_away_iso (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    {X X' : PolarisedAbelianScheme g d n S} (hX : PolarisedAbelianScheme.Iso X X')
    (t : WeilStructure O star sig X) (t' : WeilStructure O star sig X')
    {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (Xl : ∀ i, PolarisedAbelianScheme g d n (Localization.Away (r i)))
    (tl : ∀ i, WeilStructure O star sig (Xl i))
    (Xl' : ∀ i, PolarisedAbelianScheme g d n (Localization.Away (r i)))
    (tl' : ∀ i, WeilStructure O star sig (Xl' i))
    (ht : ∀ i, WeilStructure.IsPullback (algebraMap S (Localization.Away (r i))) t (tl i))
    (ht' : ∀ i, WeilStructure.IsPullback (algebraMap S (Localization.Away (r i))) t' (tl' i))
    (hloc : ∀ i, WeilStructure.Iso (tl i) (tl' i)) :
    WeilStructure.Iso t t' := by
  obtain ⟨e, he, hmul, hP, hpol⟩ := hX
  have hE : SatisfyingUniversalFamily.IsLocalPullbackHom (𝟙 _) X' X e.hom := by
    refine ⟨IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩, fun t₀ x y => ?_, fun i => ?_, hpol⟩
    · refine (hmul t₀ x y).trans ?_
      exact WeilModuliU6aDescentProofs.mul_coe_congr X'.L (Category.comp_id t₀).symm rfl rfl
    · rw [hP i, Category.id_comp]
  choose c hc hcact using ht
  choose c' hc' hcact' using ht'
  choose el hel hlact using hloc
  have hmU : ∀ i, IsUnit ((n : ℕ) : Localization.Away (r i)) := fun i => by
    have := hn'.map (algebraMap S (Localization.Away (r i))); rwa [map_natCast] at this
  have key : ∀ i, c i ≫ e.hom = (el i).hom ≫ c' i := by
    intro i
    have h1 := (hE.comp (hc i)).congr_base (Category.comp_id _)
    have h2 := ((hc' i).comp (hel i)).congr_base (Category.id_comp _)
    exact SatisfyingUniversalFamily.isLocalPullbackHom_unique hn _ (hmU i) h1 h2
  let 𝒰 : X.A.OpenCover := Scheme.Cover.mkOfCovers (Fin k) (fun i => (Xl i).A) c
    (WeilModuliU6aDescentProofs.exists_mem_range_chart hr hc)
    (fun i => WeilModuliU6aDescentProofs.isOpenImmersion_chart hc i)
  refine ⟨e, hE, fun x => 𝒰.hom_ext _ _ fun (i : Fin k) => ?_⟩
  change c i ≫ t.act x ≫ e.hom = c i ≫ e.hom ≫ t'.act x
  rw [← reassoc_of% (hcact i x), key i, reassoc_of% (hlact i x), hcact' i x, reassoc_of% (key i)]

variable {𝒪 : Type} [CommRing 𝒪] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
  {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
  {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
    PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
  {M₁ : Scheme.{0}} {Z : M.affineOpens → Scheme.{0}} {ζ : ∀ U : M.affineOpens, Z U ⟶ Spec (CommRingCat.of Γ(M, U))}

/-- U6b step: Weil structures on base changes of a chart object along equal ring maps with the same point are
isomorphic.
Source: FLT at 6e837e75, the Sol file of
`CerednikDrinfeld.QM.ptQ_surjective_and_iso_of_ptQ_eq_of_affineCharts_of_isMaximalOrder_of_isUnit_two_satisfying`,
the step `samePt` (adapted from `QMStructure` to `WeilStructure`, with U6a's `ptZ_eq_of_iso`; checked against
source). -/
theorem iso_of_ptZ_eq (XU : ∀ U : M.affineOpens, PolarisedAbelianScheme g d n Γ(M, U))
    (ptZ : ∀ (U : M.affineOpens) (T : Type) [CommRing T] (φ : Γ(M, U) →+* T)
      (X' : PolarisedAbelianScheme g d n T), PolarisedAbelianScheme.IsPullback φ (XU U) X' →
        WeilStructure O star sig X' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U))
    (hrep : ∀ U : M.affineOpens, WeilStructure.Represents O star sig (XU U) (ζ U) (ptZ U))
    (U : M.affineOpens) (T : Type) [CommRing T] (φ₁ φ₂ : Γ(M, U) →+* T) (e : φ₁ = φ₂)
    (X₁ X₂ : PolarisedAbelianScheme g d n T)
    (h₁ : PolarisedAbelianScheme.IsPullback φ₁ (XU U) X₁) (h₂ : PolarisedAbelianScheme.IsPullback φ₂ (XU U) X₂)
    (s₁ : WeilStructure O star sig X₁) (s₂ : WeilStructure O star sig X₂)
    (heq : (ptZ U T φ₁ X₁ h₁ s₁).1 = (ptZ U T φ₂ X₂ h₂ s₂).1) : WeilStructure.Iso s₁ s₂ := by
  subst e
  have hIso : PolarisedAbelianScheme.Iso X₁ X₂ :=
    AlgebraicGeometry.PolarisedAbelianScheme.Iso.baseChange φ₁ (XU U) (XU U) X₁ X₂
      ((AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans).1 (XU U)) h₁ h₂
  obtain ⟨s₁', hs₁'⟩ := WeilModuliU6aTransitionProofs.exists_iso_of_polarisedAbelianScheme_iso hIso s₁
  have hpt : ptZ U T φ₁ X₁ h₁ s₁ = ptZ U T φ₁ X₂ h₂ s₁' :=
    WeilModuliU6aTransitionProofs.ptZ_eq_of_iso (hrep U) T φ₁ X₁ X₂ h₁ h₂ s₁ s₁' hs₁'
  have : s₁' = s₂ := (hrep U).inj T φ₁ X₂ h₂ s₁' s₂ (hpt.symm.trans (Subtype.ext heq))
  subst this
  exact hs₁'

/-- U6b step: Weil structures over two affine charts with the same point in the glued scheme are isomorphic.
Source: FLT at 6e837e75, the Sol file of
`CerednikDrinfeld.QM.ptQ_surjective_and_iso_of_ptQ_eq_of_affineCharts_of_isMaximalOrder_of_isUnit_two_satisfying`,
lemma `PQH.iso_of_ptZ_comp_openImmersion_eq_satisfying` (adapted from `QMStructure` to `WeilStructure`, with
`WeilStructure.Represents` in place of `hsurjZ`, `hinjZ`; checked against source). -/
theorem iso_of_ptZ_comp_eq
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (hQbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (X : PolarisedAbelianScheme g d n S) (X' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ X X' → Q S X → Q S' X')
    (hsep : ∀ U V : M.affineOpens, IsAffineOpen ((U : M.Opens) ⊓ (V : M.Opens)))
    (f : M₁ ⟶ M)
    (XU : ∀ U : M.affineOpens, PolarisedAbelianScheme g d n Γ(M, U))
    (hQU : ∀ U : M.affineOpens, Q Γ(M, U) (XU U))
    (hXU : ∀ U : M.affineOpens, (pt Γ(M, U) (U.2.fromSpec ≫ πM) ⟨XU U, hQU U⟩).1 = U.2.fromSpec)
    (ι : ∀ U : M.affineOpens, Z U ⟶ M₁) [∀ U : M.affineOpens, IsOpenImmersion (ι U)]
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
    (S' : Type) [CommRing S'] (p : Spec (CommRingCat.of S') ⟶ M)
    (U₁ U₂ : M.affineOpens) (φ₁ : Γ(M, U₁) →+* S') (φ₂ : Γ(M, U₂) →+* S')
    (hφ₁ : Spec.map (CommRingCat.ofHom φ₁) ≫ U₁.2.fromSpec = p)
    (hφ₂ : Spec.map (CommRingCat.ofHom φ₂) ≫ U₂.2.fromSpec = p)
    (X₁ X₂ : PolarisedAbelianScheme g d n S')
    (hX₁ : PolarisedAbelianScheme.IsPullback φ₁ (XU U₁) X₁) (hX₂ : PolarisedAbelianScheme.IsPullback φ₂ (XU U₂) X₂)
    (t₁ : WeilStructure O star sig X₁) (t₂ : WeilStructure O star sig X₂)
    (h₁₂ : (ptZ U₁ S' φ₁ X₁ hX₁ t₁).1 ≫ ι U₁ = (ptZ U₂ S' φ₂ X₂ hX₂ t₂).1 ≫ ι U₂) :
    WeilStructure.Iso t₁ t₂ := by
  classical
  set v := (ptZ U₁ S' φ₁ X₁ hX₁ t₁).1 ≫ ι U₁ with hv
  have hvf : v ≫ f = p := by
    rw [hv, Category.assoc, (hsq U₁).w, ← Category.assoc, (ptZ U₁ S' φ₁ X₁ hX₁ t₁).2, hφ₁]
  obtain ⟨W, hW⟩ : ∃ W : M.affineOpens, (W : M.Opens) = (U₁ : M.Opens) ⊓ (U₂ : M.Opens) :=
    ⟨⟨(U₁ : M.Opens) ⊓ (U₂ : M.Opens), hsep U₁ U₂⟩, rfl⟩
  have hW₁ : (W : M.Opens) ≤ (U₁ : M.Opens) := by rw [hW]; exact inf_le_left
  have hW₂ : (W : M.Opens) ≤ (U₂ : M.Opens) := by rw [hW]; exact inf_le_right
  have hpU : ∀ (U : M.affineOpens) (φ : Γ(M, U) →+* S'), Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec = p →
      Set.range p.base ⊆ ((U : M.Opens) : Set M) := by
    intro U φ hφ; rw [← hφ, ← U.2.range_fromSpec]
    rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩
  have hpW : Set.range p.base ⊆ Set.range W.2.fromSpec.base := by
    rw [W.2.range_fromSpec, hW]
    exact fun x hx => ⟨hpU U₁ φ₁ hφ₁ hx, hpU U₂ φ₂ hφ₂ hx⟩
  obtain ⟨bW, hbW⟩ : ∃ bW : Spec (CommRingCat.of S') ⟶ Spec Γ(M, W), bW ≫ W.2.fromSpec = p :=
    have := WeilModuliU6bCharts.isOpenImmersion_fromSpec W
    ⟨IsOpenImmersion.lift W.2.fromSpec p hpW, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨φW, hφW⟩ : ∃ φW : Γ(M, W) →+* S', Spec.map (CommRingCat.ofHom φW) = bW :=
    ⟨(Spec.preimage bW).hom, WeilModuliU6bCharts.specMap_preimage_hom bW⟩
  obtain ⟨zW, hzW1, hzW2⟩ : ∃ zW : Spec (CommRingCat.of S') ⟶ Z W, zW ≫ ι W = v ∧
      zW ≫ ζ W = Spec.map (CommRingCat.ofHom φW) :=
    ⟨(hsq W).lift v (Spec.map (CommRingCat.ofHom φW)) (by rw [hvf, hφW, hbW]), (hsq W).lift_fst _ _ _,
      (hsq W).lift_snd _ _ _⟩
  obtain ⟨XW, hXW⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback φW (XU W)
  obtain ⟨tW, htW⟩ := (hrep W).surj S' φW XW hXW ⟨zW, hzW2⟩
  have key : ∀ (U : M.affineOpens) (hWU : (W : M.Opens) ≤ (U : M.Opens)) (φ : Γ(M, U) →+* S')
      (hφ : Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec = p)
      (X' : PolarisedAbelianScheme g d n S') (hX' : PolarisedAbelianScheme.IsPullback φ (XU U) X')
      (t' : WeilStructure O star sig X'), (ptZ U S' φ X' hX' t').1 ≫ ι U = v → WeilStructure.Iso tW t' := by
    intro U hWU φ hφ X' hX' t' hv'
    have hres : φW.comp (M.presheaf.map (homOfLE hWU).op).hom = φ := by
      apply WeilModuliU6bCharts.ringHom_eq_of_specMap_comp_fromSpec U
      rw [hφ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
        CommRingCat.ofHom_hom, U.2.map_fromSpec W.2 (homOfLE hWU).op,
        hφW, hbW]
    have hsW : Spec.map (CommRingCat.ofHom φW) ≫ (W.2.fromSpec ≫ πM) = p ≫ πM := by
      rw [← Category.assoc, hφW, hbW]
    have hsU : Spec.map (CommRingCat.ofHom φ) ≫ (U.2.fromSpec ≫ πM) = p ≫ πM := by rw [← Category.assoc, hφ]
    have hIso : PolarisedAbelianScheme.Iso XW X' := by
      refine hM.pt_injective S' (p ≫ πM) ⟨XW, hQbc _ _ φW (XU W) XW hXW (hQU W)⟩
        ⟨X', hQbc _ _ φ (XU U) X' hX' (hQU U)⟩ ?_
      apply Subtype.ext
      rw [hM.pt_pullback _ _ φW (W.2.fromSpec ≫ πM) _ hsW ⟨XU W, hQU W⟩
          ⟨XW, hQbc _ _ φW (XU W) XW hXW (hQU W)⟩ hXW, hXU, hφW, hbW,
        hM.pt_pullback _ _ φ (U.2.fromSpec ≫ πM) _ hsU ⟨XU U, hQU U⟩ ⟨X', hQbc _ _ φ (XU U) X' hX' (hQU U)⟩ hX',
        hXU, hφ]
    obtain ⟨tT, htT⟩ := WeilModuliU6aTransitionProofs.exists_iso_of_polarisedAbelianScheme_iso hIso tW
    have hX'' : PolarisedAbelianScheme.IsPullback (φW.comp (M.presheaf.map (homOfLE hWU).op).hom) (XU U) X' :=
      hres ▸ hX'
    have hc := hcompat U W hWU S' φW XW X' hXW hX'' tW tT htT
    rw [congrArg Subtype.val htW, hzW1, ← hv'] at hc
    have hgen : ∀ (ψ₁ ψ₂ : Γ(M, U) →+* S') (e : ψ₁ = ψ₂) (h₁ : PolarisedAbelianScheme.IsPullback ψ₁ (XU U) X')
        (h₂ : PolarisedAbelianScheme.IsPullback ψ₂ (XU U) X') (s : WeilStructure O star sig X'),
        (ptZ U S' ψ₁ X' h₁ s).1 = (ptZ U S' ψ₂ X' h₂ s).1 := by
      intro ψ₁ ψ₂ e h₁ h₂ s; subst e; rfl
    have h1 : (ptZ U S' φ X' hX' t').1 = (ptZ U S' φ X' hX' tT).1 := by
      rw [← cancel_mono (ι U), hc, hgen _ _ hres hX'' hX' tT]
    have : t' = tT := (hrep U).inj S' φ X' hX' t' tT (Subtype.ext h1)
    subst this
    exact htT
  have i1 : WeilStructure.Iso tW t₁ := key U₁ hW₁ φ₁ hφ₁ X₁ hX₁ t₁ hv.symm
  have i2 : WeilStructure.Iso tW t₂ := key U₂ hW₂ φ₂ hφ₂ X₂ hX₂ t₂ (by rw [hv]; exact h₁₂.symm)
  exact WeilModuliU6aTransitionProofs.iso_trans (WeilModuliU6aTransitionProofs.iso_symm i1) i2

/-! ## The four clauses of the fine moduli of Weil pairs -/

/-- U6b step: the point map respects isomorphisms of Weil pairs.
Source: FLT at 6e837e75, Thm. `CerednikDrinfeld.QM.ptQ_eq_of_iso_and_ptQ_eq_comp_of_isPullback_of_affineCharts_satisfying`,
first clause (adapted from `QMStructure` to `WeilStructure` and Weil pairs; checked against source). -/
theorem ptK_iso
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
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      WeilPair O star sig g d n Q S → SchemeHomOver s (f ≫ πM))
    (hptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : WeilPair O star sig g d n Q S), (ptK S s u).1 ≫ f = (pt S s u.1).1 ∧
        ∀ (S' : Type) [CommRing S'] (ψ : S →+* S') (v : Spec (CommRingCat.of S') ⟶ M₁),
          WeilModuliU6bCharts.IsChartAnswer pt XU ι ptZ s u S' ψ v → Spec.map (CommRingCat.ofHom ψ) ≫ (ptK S s u).1 = v)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (u u' : WeilPair O star sig g d n Q S) (hI : WeilStructure.Iso u.2 u'.2) : ptK S s u = ptK S s u' := by
  have hpt : pt S s u.1 = pt S s u'.1 :=
    hM.pt_iso S s u.1 u'.1 (WeilModuliU6bCharts.polarisedIso_of_iso hI)
  obtain ⟨q₀, -, -, hB⟩ :=
    WeilModuliU6bCharts.exists_chartPoint hM hQbc hsep f XU hQU hXU ι hsq ptZ hrep hcompat S s u
  apply Subtype.ext
  refine (hB _ (hptK S s u).2).trans (hB _ ?_).symm
  intro S' _ ψ v hv
  obtain ⟨U, φ, hφ, Xb, tb, hXb, htb, X'', hX'', t'', hi, rfl⟩ := hv
  obtain ⟨X'b, hX'b⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback ψ u'.1.val
  obtain ⟨t'b, ht'b⟩ := WeilStructure.exists_isPullback ψ hX'b u'.2
  have h1 : WeilStructure.Iso tb t'b :=
    WeilModuliU6aTransitionProofs.iso_of_isPullback_of_isPullback ψ hI htb ht'b
  have h2 : WeilStructure.Iso t'b t'' :=
    WeilModuliU6aTransitionProofs.iso_trans (WeilModuliU6aTransitionProofs.iso_symm h1) hi
  rw [hpt] at hφ
  exact (hptK S s u').2 S' ψ _ ⟨U, φ, hφ, X'b, t'b, hX'b, ht'b, X'', hX'', t'', h2, rfl⟩

/-- U6b step: the point map is compatible with base change of Weil pairs. A Weil base change keeps the
polarisation only locally on the base, so the target is first replaced by an FLT base change of the source
(isomorphic to it, `ptK_iso`).
Source: FLT at 6e837e75, Thm. `CerednikDrinfeld.QM.ptQ_eq_of_iso_and_ptQ_eq_comp_of_isPullback_of_affineCharts_satisfying`,
second clause (adapted from `QMStructure` to `WeilStructure` and Weil pairs; checked against source). -/
theorem ptK_pullback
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
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      WeilPair O star sig g d n Q S → SchemeHomOver s (f ≫ πM))
    (hptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : WeilPair O star sig g d n Q S), (ptK S s u).1 ≫ f = (pt S s u.1).1 ∧
        ∀ (S' : Type) [CommRing S'] (ψ : S →+* S') (v : Spec (CommRingCat.of S') ⟶ M₁),
          WeilModuliU6bCharts.IsChartAnswer pt XU ι ptZ s u S' ψ v → Spec.map (CommRingCat.ofHom ψ) ≫ (ptK S s u).1 = v)
    (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
    (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪))
    (hs : Spec.map (CommRingCat.ofHom φ) ≫ s = s')
    (u : WeilPair O star sig g d n Q S) (u' : WeilPair O star sig g d n Q S')
    (hPB : WeilStructure.IsPullback φ u.2 u'.2) :
    (ptK S' s' u').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptK S s u).1 := by
  obtain ⟨X'', hX''⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback φ u.1.val
  obtain ⟨w'', hw''⟩ := WeilStructure.exists_isPullback φ hX'' u.2
  have hQ'' : Q S' X'' := hQbc _ _ φ u.1.val X'' hX'' u.1.prop
  have hI : WeilStructure.Iso w'' u'.2 :=
    WeilModuliU6aTransitionProofs.iso_of_isPullback_of_isPullback φ (WeilModuliU6aTransitionProofs.iso_refl u.2)
      hw'' hPB
  have hiso := ptK_iso hM hQbc hsep f XU hQU hXU ι hsq ptZ hrep hcompat ptK hptK S' s' ⟨⟨X'', hQ''⟩, w''⟩ u' hI
  rw [← hiso]
  have hpt : (pt S' s' ⟨X'', hQ''⟩).1 = Spec.map (CommRingCat.ofHom φ) ≫ (pt S s u.1).1 :=
    hM.pt_pullback S S' φ s s' hs u.1 ⟨X'', hQ''⟩ hX''
  obtain ⟨q₀, -, -, hB⟩ := WeilModuliU6bCharts.exists_chartPoint hM hQbc hsep f XU hQU hXU ι hsq ptZ hrep hcompat
    S' s' ⟨⟨X'', hQ''⟩, w''⟩
  refine (hB _ (hptK S' s' ⟨⟨X'', hQ''⟩, w''⟩).2).trans (hB _ ?_).symm
  intro S'' _ ψ v hv
  obtain ⟨U, φU, hφU, X'b, t'b, hX'b, ht'b, X''', hX''', t''', hi, rfl⟩ := hv
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine (hptK S s u).2 S'' (ψ.comp φ) _ ⟨U, φU, ?_, X'b, t'b,
    AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans φ ψ u.1.val X'' X'b hX'' hX'b,
    WeilModuliU6bCharts.isPullback_trans hw'' ht'b, X''', hX''', t''', hi, rfl⟩
  rw [hφU, hpt, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- U6b step: every point of `M₁` over `Spec S` comes from a Weil pair: the object from `M`, the Weil structure glued
from the chart points by U6a's descent statement.
Source: FLT at 6e837e75, Thm.
`CerednikDrinfeld.QM.ptQ_surjective_and_iso_of_ptQ_eq_of_affineCharts_of_isMaximalOrder_of_isUnit_two_satisfying`, first
clause (adapted from `QMStructure` to `WeilStructure` and Weil pairs; the QM descent
`QMStructure.exists_forall_isPullback_of_forall_away_of_isMaximalOrder_of_isUnit_two` becomes U6a's
`WeilModuli.weilStructure_exists_forall_isPullback_of_forall_away`, which needs neither `IsUnit 2` nor a maximal order;
checked against source). -/
theorem ptK_surjective (hn : 3 ≤ n) (hnU : ∀ U : M.affineOpens, IsUnit ((n : ℕ) : Γ(M, U)))
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (hQbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (X : PolarisedAbelianScheme g d n S) (X' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ X X' → Q S X → Q S' X')
    (hsep : ∀ U V : M.affineOpens, IsAffineOpen ((U : M.Opens) ⊓ (V : M.Opens)))
    (f : M₁ ⟶ M)
    (XU : ∀ U : M.affineOpens, PolarisedAbelianScheme g d n Γ(M, U))
    (hQU : ∀ U : M.affineOpens, Q Γ(M, U) (XU U))
    (hXU : ∀ U : M.affineOpens, (pt Γ(M, U) (U.2.fromSpec ≫ πM) ⟨XU U, hQU U⟩).1 = U.2.fromSpec)
    (ι : ∀ U : M.affineOpens, Z U ⟶ M₁) [∀ U : M.affineOpens, IsOpenImmersion (ι U)]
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
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      WeilPair O star sig g d n Q S → SchemeHomOver s (f ≫ πM))
    (hptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : WeilPair O star sig g d n Q S), (ptK S s u).1 ≫ f = (pt S s u.1).1 ∧
        ∀ (S' : Type) [CommRing S'] (ψ : S →+* S') (v : Spec (CommRingCat.of S') ⟶ M₁),
          WeilModuliU6bCharts.IsChartAnswer pt XU ι ptZ s u S' ψ v → Spec.map (CommRingCat.ofHom ψ) ≫ (ptK S s u).1 = v)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s (f ≫ πM)) :
    ∃ u : WeilPair O star sig g d n Q S, ptK S s u = x := by
  classical
  have hps : (x.1 ≫ f) ≫ πM = s := by rw [Category.assoc]; exact x.2
  obtain ⟨X, hX⟩ := hM.pt_surjective S s ⟨x.1 ≫ f, hps⟩
  have hX1 : (pt S s X).1 = x.1 ≫ f := congrArg Subtype.val hX
  obtain ⟨k, r, hr, hcov⟩ := exists_cover (x.1 ≫ f)
  choose U hU using hcov
  have hrange : ∀ i, Set.range (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫
      x.1 ≫ f).base ⊆ Set.range (U i).2.fromSpec.base := fun i => by
    rw [(U i).2.range_fromSpec]; exact hU i
  have hlift : ∀ i, ∃ b : Spec (CommRingCat.of (Localization.Away (r i))) ⟶ Spec Γ(M, U i),
      b ≫ (U i).2.fromSpec = Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ x.1 ≫ f :=
    fun i => by
      have := WeilModuliU6bCharts.isOpenImmersion_fromSpec (U i)
      exact ⟨IsOpenImmersion.lift _ _ (hrange i), IsOpenImmersion.lift_fac _ _ _⟩
  choose bmap hb using hlift
  choose φ hφ using fun i => (⟨(Spec.preimage (bmap i)).hom, WeilModuliU6bCharts.specMap_preimage_hom (bmap i)⟩ :
    ∃ φ : Γ(M, U i) →+* Localization.Away (r i), Spec.map (CommRingCat.ofHom φ) = bmap i)
  have hφ' : ∀ i, Spec.map (CommRingCat.ofHom (φ i)) ≫ (U i).2.fromSpec =
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ (pt S s X).1 := fun i => by
    rw [hφ, hb, hX1]
  have hw : ∀ i, (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ x.1) ≫ f =
      Spec.map (CommRingCat.ofHom (φ i)) ≫ (U i).2.fromSpec := fun i => by rw [Category.assoc, hφ, hb]
  choose z hz1 hz2 using fun i => (⟨(hsq (U i)).lift _ _ (hw i), (hsq (U i)).lift_fst _ _ _,
      (hsq (U i)).lift_snd _ _ _⟩ : ∃ z : Spec (CommRingCat.of (Localization.Away (r i))) ⟶ Z (U i),
        z ≫ ι (U i) = Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ x.1 ∧
        z ≫ ζ (U i) = Spec.map (CommRingCat.ofHom (φ i)))
  choose X₂ hX₂ using fun i => AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback (φ i) (XU (U i))
  choose t₂ ht₂ using fun i => (hrep (U i)).surj _ (φ i) (X₂ i) (hX₂ i) ⟨z i, hz2 i⟩
  choose Xl hXl using fun i =>
    AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback (algebraMap S (Localization.Away (r i))) X.val
  have hss : ∀ i, Spec.map (CommRingCat.ofHom (φ i)) ≫ ((U i).2.fromSpec ≫ πM) =
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ s := fun i => by
    rw [← Category.assoc, hφ', Category.assoc, (pt S s X).2]
  have hIso : ∀ i, PolarisedAbelianScheme.Iso (X₂ i) (Xl i) := fun i => by
    refine hM.pt_injective (Localization.Away (r i))
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ s)
      ⟨X₂ i, hQbc _ _ (φ i) (XU (U i)) (X₂ i) (hX₂ i) (hQU (U i))⟩
      ⟨Xl i, hQbc _ _ (algebraMap S (Localization.Away (r i))) X.val (Xl i) (hXl i) X.prop⟩ ?_
    apply Subtype.ext
    rw [hM.pt_pullback _ _ (φ i) ((U i).2.fromSpec ≫ πM) _ (hss i) ⟨XU (U i), hQU (U i)⟩
        ⟨X₂ i, hQbc _ _ (φ i) (XU (U i)) (X₂ i) (hX₂ i) (hQU (U i))⟩ (hX₂ i), hXU,
      hM.pt_pullback S _ (algebraMap S (Localization.Away (r i))) s _ rfl X
        ⟨Xl i, hQbc _ _ (algebraMap S (Localization.Away (r i))) X.val (Xl i) (hXl i) X.prop⟩ (hXl i), hφ']
  choose tl htl using fun i => WeilModuliU6aTransitionProofs.exists_iso_of_polarisedAbelianScheme_iso (hIso i) (t₂ i)
  have hnS : IsUnit ((n : ℕ) : S) := isUnit_of_forall_away r hr n fun i => by
    have := (hnU (U i)).map (φ i); rwa [map_natCast] at this
  have hagree : ∀ (i j : Fin k)
      (Y : PolarisedAbelianScheme g d n (Localization.Away (r i * r j))) (sY : WeilStructure O star sig Y)
      (Y' : PolarisedAbelianScheme g d n (Localization.Away (r i * r j))) (sY' : WeilStructure O star sig Y'),
      WeilStructure.IsPullback (IsLocalization.Away.awayToAwayRight (r i) (r j) :
        Localization.Away (r i) →+* Localization.Away (r i * r j)) (tl i) sY →
      WeilStructure.IsPullback (IsLocalization.Away.awayToAwayLeft (r j) (r i) :
        Localization.Away (r j) →+* Localization.Away (r i * r j)) (tl j) sY' →
      WeilStructure.Iso sY sY' := by
    intro i j Y sY Y' sY' hsY hsY'
    have hp' : ∀ (c : Fin k) (χ : Localization.Away (r c) →+* Localization.Away (r i * r j)),
        χ.comp (algebraMap S (Localization.Away (r c))) = algebraMap S (Localization.Away (r i * r j)) →
        Spec.map (CommRingCat.ofHom (χ.comp (φ c))) ≫ (U c).2.fromSpec =
          Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i * r j)))) ≫ (pt S s X).1 := by
      intro c χ hχ
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hφ' c, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, hχ]
    have hpt' : ∀ (c : Fin k) (χ : Localization.Away (r c) →+* Localization.Away (r i * r j))
        (_ : χ.comp (algebraMap S (Localization.Away (r c))) = algebraMap S (Localization.Away (r i * r j)))
        (Xc : PolarisedAbelianScheme g d n (Localization.Away (r i * r j)))
        (tc : WeilStructure O star sig Xc) (_ : WeilStructure.IsPullback χ (t₂ c) tc)
        (hcc : PolarisedAbelianScheme.IsPullback (χ.comp (φ c)) (XU (U c)) Xc),
        (ptZ (U c) _ (χ.comp (φ c)) Xc hcc tc).1 ≫ ι (U c) =
          Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i * r j)))) ≫ x.1 := by
      intro c χ hχ Xc tc htc hcc
      rw [(hrep (U c)).nat _ _ (φ c) (χ.comp (φ c)) χ rfl (X₂ c) Xc (hX₂ c) hcc (t₂ c) tc htc, ht₂ c,
        Category.assoc, hz1 c, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hχ]
    obtain ⟨X₂i, hX₂i⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback
      (IsLocalization.Away.awayToAwayRight (r i) (r j) : Localization.Away (r i) →+* Localization.Away (r i * r j))
      (X₂ i)
    obtain ⟨t₂i, ht₂i⟩ := WeilStructure.exists_isPullback _ hX₂i (t₂ i)
    obtain ⟨X₂j, hX₂j⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback
      (IsLocalization.Away.awayToAwayLeft (r j) (r i) : Localization.Away (r j) →+* Localization.Away (r i * r j))
      (X₂ j)
    obtain ⟨t₂j, ht₂j⟩ := WeilStructure.exists_isPullback _ hX₂j (t₂ j)
    have hci := AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ _ _ _ (hX₂ i) hX₂i
    have hcj := AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ _ _ _ (hX₂ j) hX₂j
    have hχi := WeilModuliU6aDescentProofs.awayToAwayRight_comp (r i) (r j)
    have hχj := WeilModuliU6aDescentProofs.awayToAwayLeft_comp (r i) (r j)
    have hij : WeilStructure.Iso t₂i t₂j :=
      iso_of_ptZ_comp_eq hM hQbc hsep f XU hQU hXU ι hsq ptZ hrep hcompat (Localization.Away (r i * r j))
        (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i * r j)))) ≫ (pt S s X).1)
        (U i) (U j) _ _ (hp' i _ hχi) (hp' j _ hχj) X₂i X₂j hci hcj t₂i t₂j
        (by rw [hpt' i _ hχi X₂i t₂i ht₂i hci, hpt' j _ hχj X₂j t₂j ht₂j hcj])
    have h1 : WeilStructure.Iso t₂i sY :=
      WeilModuliU6aTransitionProofs.iso_of_isPullback_of_isPullback _ (htl i) ht₂i hsY
    have h2 : WeilStructure.Iso t₂j sY' :=
      WeilModuliU6aTransitionProofs.iso_of_isPullback_of_isPullback _ (htl j) ht₂j hsY'
    exact WeilModuliU6aTransitionProofs.iso_trans (WeilModuliU6aTransitionProofs.iso_symm h1)
      (WeilModuliU6aTransitionProofs.iso_trans hij h2)
  obtain ⟨t, ht⟩ := WeilModuli.weilStructure_exists_forall_isPullback_of_forall_away hn hnS X.val r hr Xl hXl tl
    hagree
  refine ⟨⟨X, t⟩, Subtype.ext (hom_ext_of_away r hr _ _ fun i => ?_)⟩
  rw [(hptK S s ⟨X, t⟩).2 (Localization.Away (r i)) (algebraMap S _) _
    ⟨U i, φ i, hφ' i, Xl i, tl i, hXl i, ht i, X₂ i, hX₂ i, t₂ i,
      WeilModuliU6aTransitionProofs.iso_symm (htl i), rfl⟩, ht₂ i, hz1 i]

/-- U6b step: Weil pairs with the same point in `M₁` are isomorphic: the point in `M` gives an isomorphism of the
underlying objects, the charts give local isomorphisms of the Weil structures, and these glue
(`iso_of_forall_away_iso`).
Source: FLT at 6e837e75, Thm.
`CerednikDrinfeld.QM.ptQ_surjective_and_iso_of_ptQ_eq_of_affineCharts_of_isMaximalOrder_of_isUnit_two_satisfying`, second
clause (adapted from `QMStructure` to `WeilStructure` and Weil pairs; FLT's `QMStructure.iso_of_forall_away_iso`
becomes `iso_of_forall_away_iso` with the isomorphism of the underlying objects taken from `M`; checked against
source). -/
theorem ptK_injective (hn : 3 ≤ n) (hnU : ∀ U : M.affineOpens, IsUnit ((n : ℕ) : Γ(M, U)))
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (hQbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (X : PolarisedAbelianScheme g d n S) (X' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ X X' → Q S X → Q S' X')
    (f : M₁ ⟶ M)
    (XU : ∀ U : M.affineOpens, PolarisedAbelianScheme g d n Γ(M, U))
    (hQU : ∀ U : M.affineOpens, Q Γ(M, U) (XU U))
    (hXU : ∀ U : M.affineOpens, (pt Γ(M, U) (U.2.fromSpec ≫ πM) ⟨XU U, hQU U⟩).1 = U.2.fromSpec)
    (ι : ∀ U : M.affineOpens, Z U ⟶ M₁) [∀ U : M.affineOpens, IsOpenImmersion (ι U)]
    (ptZ : ∀ (U : M.affineOpens) (T : Type) [CommRing T] (φ : Γ(M, U) →+* T)
      (X' : PolarisedAbelianScheme g d n T), PolarisedAbelianScheme.IsPullback φ (XU U) X' →
        WeilStructure O star sig X' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U))
    (hrep : ∀ U : M.affineOpens, WeilStructure.Represents O star sig (XU U) (ζ U) (ptZ U))
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      WeilPair O star sig g d n Q S → SchemeHomOver s (f ≫ πM))
    (hptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : WeilPair O star sig g d n Q S), (ptK S s u).1 ≫ f = (pt S s u.1).1 ∧
        ∀ (S' : Type) [CommRing S'] (ψ : S →+* S') (v : Spec (CommRingCat.of S') ⟶ M₁),
          WeilModuliU6bCharts.IsChartAnswer pt XU ι ptZ s u S' ψ v → Spec.map (CommRingCat.ofHom ψ) ≫ (ptK S s u).1 = v)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (u u' : WeilPair O star sig g d n Q S) (heq : ptK S s u = ptK S s u') : WeilStructure.Iso u.2 u'.2 := by
  classical
  have hpt1 : (pt S s u.1).1 = (pt S s u'.1).1 := by
    rw [← (hptK S s u).1, ← (hptK S s u').1, heq]
  have hIsoX : PolarisedAbelianScheme.Iso u.1.val u'.1.val := hM.pt_injective S s u.1 u'.1 (Subtype.ext hpt1)
  obtain ⟨k, r, hr, hcov⟩ := exists_cover (pt S s u.1).1
  choose U hU using hcov
  have hU' : ∀ i, Set.range (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫
      (pt S s u'.1).1).base ⊆ ((U i : M.Opens) : Set M) := fun i => by rw [← hpt1]; exact hU i
  choose φ hφ Xl tl hXl htl X₂ hX₂ t₂ hi using fun i =>
    WeilModuliU6bCharts.exists_ringHom_isPullback_iso_of_range_subset hM hQbc (U i) (XU (U i)) (hQU (U i))
      (hXU (U i)) S s u (Localization.Away (r i)) (algebraMap S _) (hU i)
  choose φ' hφ' Xl' tl' hXl' htl' X₃ hX₃ t₃ hi' using fun i =>
    WeilModuliU6bCharts.exists_ringHom_isPullback_iso_of_range_subset hM hQbc (U i) (XU (U i)) (hQU (U i))
      (hXU (U i)) S s u' (Localization.Away (r i)) (algebraMap S _) (hU' i)
  have hnS : IsUnit ((n : ℕ) : S) := isUnit_of_forall_away r hr n fun i => by
    have := (hnU (U i)).map (φ i); rwa [map_natCast] at this
  have hφeq : ∀ i, φ' i = φ i := fun i =>
    WeilModuliU6bCharts.ringHom_eq_of_specMap_comp_fromSpec (U i) (φ' i) (φ i) (by rw [hφ' i, hφ i, hpt1])
  have hloc : ∀ i, WeilStructure.Iso (tl i) (tl' i) := by
    intro i
    have e1 := (hptK S s u).2 (Localization.Away (r i)) (algebraMap S _) _
      ⟨U i, φ i, hφ i, Xl i, tl i, hXl i, htl i, X₂ i, hX₂ i, t₂ i, hi i, rfl⟩
    have e2 := (hptK S s u').2 (Localization.Away (r i)) (algebraMap S _) _
      ⟨U i, φ' i, hφ' i, Xl' i, tl' i, hXl' i, htl' i, X₃ i, hX₃ i, t₃ i, hi' i, rfl⟩
    have e3 : (ptZ (U i) _ (φ i) (X₂ i) (hX₂ i) (t₂ i)).1 = (ptZ (U i) _ (φ' i) (X₃ i) (hX₃ i) (t₃ i)).1 := by
      rw [← cancel_mono (ι (U i)), ← e1, ← e2, heq]
    have h23 : WeilStructure.Iso (t₂ i) (t₃ i) :=
      iso_of_ptZ_eq XU ptZ hrep (U i) _ (φ i) (φ' i) (hφeq i).symm _ _ (hX₂ i) (hX₃ i) _ _ e3
    exact WeilModuliU6aTransitionProofs.iso_trans (hi i)
      (WeilModuliU6aTransitionProofs.iso_trans h23 (WeilModuliU6aTransitionProofs.iso_symm (hi' i)))
  exact iso_of_forall_away_iso hn hnS hIsoX u.2 u'.2 r hr Xl tl Xl' tl' htl htl' hloc

end Weil

/-! ## The body -/

/-- U6b body of `WeilModuli.weilPair_exists_isFineModuli_of_finiteType`: over a finitely generated `ℤ`-algebra `𝒪`, the
fine moduli of Weil pairs exists, finite over a given fine moduli `M₀` of the underlying objects, compatibly with the
point maps. The hypotheses `hQiso`, `hqc` and `hAF` are not used here; `h3` and `hsig` (F-U2-3) are mapped to every
affine chart of `M₀` for `hW2`. Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`CerednikDrinfeld.QM.exists_represents_qmStructure_pairs_of_satisfying_isFineModuli_of_qmStructure_of_isUnit_two_of_finiteType`
(`Theorems/Thm_CerednikDrinfeld_QM_exists_represents_qmStructure_pairs_of_satisfying_isFineModuli_of_qmStructure_of_isUnit_two_of_finiteType.lean`
l.38) and its Sol file (adapted from QM objects to W1's Weil pairs; the QM nodes it calls are adapted in this file and
in `WeilModuliU6bCharts`; checked against source). -/
theorem weilPair_exists_isFineModuli_of_finiteType_aux (O : Type) [CommRing O] (star : O → O) (sig : ℕ)
    {g d n : ℕ} (hn : 3 ≤ n) {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (_hQiso : ∀ (S : Type) [CommRing S] (u u' : PolarisedAbelianScheme g d n S),
      PolarisedAbelianScheme.Iso u u' → Q S u → Q S u')
    (𝒪 : Type) [CommRing 𝒪] [Algebra.FiniteType ℤ 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) (h2 : IsUnit (2 : 𝒪))
    (h3 : IsUnit (3 : 𝒪)) (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → IsUnit ((p : ℕ) : 𝒪))
    (hW2 : ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R], IsUnit ((n : ℕ) : R) → IsUnit (2 : R) →
      IsUnit (3 : R) → (∀ p : ℕ, p.Prime → p ≤ sig → IsUnit ((p : ℕ) : R)) →
      ∀ X : PolarisedAbelianScheme g d n R,
        ∃ (Z : Scheme.{0}) (ζ : Z ⟶ Spec (CommRingCat.of R))
          (ptZ : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T),
            PolarisedAbelianScheme.IsPullback φ X X' → WeilStructure O star sig X' →
              SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ),
          IsFinite ζ ∧ LocallyOfFinitePresentation ζ ∧ WeilStructure.Represents O star sig X ζ ptZ)
    {M₀ : Scheme.{0}} {πM₀ : M₀ ⟶ Spec (CommRingCat.of 𝒪)}
    {pt₀ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM₀}
    (hM₀ : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M₀ πM₀ pt₀)
    (hsep : IsSeparated πM₀) (_hqc : QuasiCompact πM₀) (hlfp : LocallyOfFinitePresentation πM₀)
    (_hAF : ∀ F : Finset M₀, ∃ U : M₀.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) :
    ∃ (MK₀ : Scheme.{0}) (πK₀ : MK₀ ⟶ Spec (CommRingCat.of 𝒪))
      (ptK₀ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        WeilPair O star sig g d n Q S → SchemeHomOver s πK₀) (φ₀ : MK₀ ⟶ M₀),
      WeilPair.IsFineModuli O star sig g d n Q MK₀ πK₀ ptK₀ ∧ φ₀ ≫ πM₀ = πK₀ ∧ IsFinite φ₀ ∧
      ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
        (u : WeilPair O star sig g d n Q S), (ptK₀ S s u).1 ≫ φ₀ = (pt₀ S s u.1).1 := by
  have hXQ : ∀ U : M₀.affineOpens, ∃ X : PolarisedAbelianScheme.Satisfying g d n Q Γ(M₀, U),
      (pt₀ Γ(M₀, U) (U.2.fromSpec ≫ πM₀) X).1 = U.2.fromSpec := fun U => by
    obtain ⟨X, hX⟩ := hM₀.pt_surjective Γ(M₀, U) (U.2.fromSpec ≫ πM₀) ⟨U.2.fromSpec, rfl⟩
    exact ⟨X, by rw [hX]⟩
  choose XQ hXQ using hXQ
  obtain ⟨XU, hQU, hXU⟩ : ∃ (XU : ∀ U : M₀.affineOpens, PolarisedAbelianScheme g d n Γ(M₀, U))
      (hQU : ∀ U : M₀.affineOpens, Q Γ(M₀, U) (XU U)),
      ∀ U : M₀.affineOpens, (pt₀ Γ(M₀, U) (U.2.fromSpec ≫ πM₀) ⟨XU U, hQU U⟩).1 = U.2.fromSpec :=
    ⟨fun U => (XQ U).val, fun U => (XQ U).prop, fun U => hXQ U⟩
  have hnU : ∀ U : M₀.affineOpens, IsUnit ((n : ℕ) : Γ(M₀, U)) := fun U => by
    have h := hn'.map ((πM₀.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of 𝒪)).inv.hom)
    simpa using h
  have h2U : ∀ U : M₀.affineOpens, IsUnit (2 : Γ(M₀, U)) := fun U => by
    have h2' : IsUnit ((2 : ℕ) : 𝒪) := by exact_mod_cast h2
    have h := h2'.map ((πM₀.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of 𝒪)).inv.hom)
    rw [map_natCast] at h
    exact_mod_cast h
  have h3U : ∀ U : M₀.affineOpens, IsUnit (3 : Γ(M₀, U)) := fun U => by
    have h3' : IsUnit ((3 : ℕ) : 𝒪) := by exact_mod_cast h3
    have h := h3'.map ((πM₀.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of 𝒪)).inv.hom)
    rw [map_natCast] at h
    exact_mod_cast h
  have hsigU : ∀ U : M₀.affineOpens, ∀ p : ℕ, p.Prime → p ≤ sig → IsUnit ((p : ℕ) : Γ(M₀, U)) :=
    fun U p hp hps => by
      have h := (hsig p hp hps).map
        ((πM₀.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of 𝒪)).inv.hom)
      simpa using h
  have hftU : ∀ U : M₀.affineOpens, Algebra.FiniteType ℤ Γ(M₀, U) := fun U => by
    have := hlfp
    have := WeilModuliU6bCharts.isOpenImmersion_fromSpec U
    have hg : LocallyOfFiniteType (Spec.map (Spec.preimage (U.2.fromSpec ≫ πM₀))) := by
      rw [Spec.map_preimage]; infer_instance
    have hQ' : RingHom.FiniteType (Spec.preimage (U.2.fromSpec ≫ πM₀)).hom :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hg
    have hZ : (algebraMap ℤ 𝒪).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
    have h := RingHom.FiniteType.comp hQ' hZ
    have he : (Spec.preimage (U.2.fromSpec ≫ πM₀)).hom.comp (algebraMap ℤ 𝒪) = algebraMap ℤ Γ(M₀, U) :=
      RingHom.ext_int _ _
    rw [he] at h
    exact RingHom.finiteType_algebraMap.mp h
  have hZ := fun U : M₀.affineOpens => @hW2 Γ(M₀, U) _ (hftU U) (hnU U) (h2U U) (h3U U) (hsigU U) (XU U)
  choose Z ζ ptZ hZfin hZlfp hrep using hZ
  obtain ⟨ρ, ρ_id, ρ_comp, hsq, hρpt⟩ :=
    WeilModuli.weilStructure_exists_transition_affineOpens O star sig hn 𝒪 hn' Q hQ M₀ πM₀ pt₀ hM₀ XU hQU hXU Z ζ
      ptZ (fun U => ⟨hZfin U, hZlfp U⟩) hrep
  obtain ⟨M₁, f, ι, hιopen, hιsq, hιρ, -, hP⟩ :=
    AlgebraicGeometry.Scheme.exists_hom_isPullback_opensInclusion_of_forall_affineOpens_isPullback
      M₀ Z (fun U => ζ U ≫ U.2.isoSpec.inv) ρ ρ_id ρ_comp hsq
  have : ∀ U : M₀.affineOpens, IsOpenImmersion (ι U) := hιopen
  have hsq' : ∀ U : M₀.affineOpens, IsPullback (ι U) (ζ U) f U.2.fromSpec := fun U => by
    have h2 : IsPullback (ζ U) (ι U) U.2.fromSpec f := by
      refine IsPullback.of_iso (hιsq U) (Iso.refl _) U.2.isoSpec (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp
      · simp
      · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc U.2.isoSpec U.1.ι).symm
      · simp
    exact h2.flip
  have hsep' : ∀ U V : M₀.affineOpens, IsAffineOpen ((U : M₀.Opens) ⊓ (V : M₀.Opens)) := by
    intro U V
    have := hsep
    have : IsSeparated (terminal.from M₀) := by
      rw [show terminal.from M₀ = πM₀ ≫ terminal.from _ from terminal.hom_ext _ _]
      infer_instance
    have : IsAffineHom (pullback.diagonal (terminal.from M₀)) := inferInstance
    exact U.2.inf V.2
  have hcompat : ∀ (U V : M₀.affineOpens) (hVU : (V : M₀.Opens) ≤ (U : M₀.Opens)) (T : Type) [CommRing T]
      (φ : Γ(M₀, V) →+* T) (X' X'' : PolarisedAbelianScheme g d n T)
      (hX' : PolarisedAbelianScheme.IsPullback φ (XU V) X')
      (hX'' : PolarisedAbelianScheme.IsPullback (φ.comp (M₀.presheaf.map (homOfLE hVU).op).hom) (XU U) X'')
      (s' : WeilStructure O star sig X') (s'' : WeilStructure O star sig X''), WeilStructure.Iso s' s'' →
      (ptZ V T φ X' hX' s').1 ≫ ι V =
        (ptZ U T (φ.comp (M₀.presheaf.map (homOfLE hVU).op).hom) X'' hX'' s'').1 ≫ ι U := by
    intro U V hVU T _ φ X' X'' hX' hX'' s' s'' h
    rw [← hιρ (show V ≤ U from hVU), ← Category.assoc, hρpt (show V ≤ U from hVU) T φ X' X'' hX' hX'' s' s'' h]
  have hq := fun (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : WeilPair O star sig g d n Q S) =>
    WeilModuliU6bCharts.exists_chartPoint hM₀ hQ hsep' f XU hQU hXU ι hsq' ptZ hrep hcompat S s u
  let ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      WeilPair O star sig g d n Q S → SchemeHomOver s (f ≫ πM₀) :=
    fun S _ s u => ⟨(hq S s u).choose, by rw [← Category.assoc, (hq S s u).choose_spec.1]; exact (pt₀ S s u.1).2⟩
  have hptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : WeilPair O star sig g d n Q S), (ptK S s u).1 ≫ f = (pt₀ S s u.1).1 ∧
        ∀ (S' : Type) [CommRing S'] (ψ : S →+* S') (v : Spec (CommRingCat.of S') ⟶ M₁),
          WeilModuliU6bCharts.IsChartAnswer pt₀ XU ι ptZ s u S' ψ v →
            Spec.map (CommRingCat.ofHom ψ) ≫ (ptK S s u).1 = v :=
    fun S _ s u => ⟨(hq S s u).choose_spec.1, (hq S s u).choose_spec.2.1⟩
  have hfinf : IsFinite f := by
    have hZL : IsZariskiLocalAtTarget @IsFinite.{0} :=
      @HasAffineProperty.instIsZariskiLocalAtTarget _ _
        IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
    refine hP @IsFinite ?_
    intro U
    have : IsFinite (ζ U) := hZfin U
    infer_instance
  refine ⟨M₁, f ≫ πM₀, ptK, f, ⟨fun S _ s u u' hI => ?_, fun S S' _ _ φ s s' hs u u' hPB => ?_,
    fun S _ s x => ?_, fun S _ s u u' heq => ?_⟩, rfl, hfinf, fun S _ s u => (hptK S s u).1⟩
  · exact ptK_iso hM₀ hQ hsep' f XU hQU hXU ι hsq' ptZ hrep hcompat ptK hptK S s u u' hI
  · exact ptK_pullback hM₀ hQ hsep' f XU hQU hXU ι hsq' ptZ hrep hcompat ptK hptK S S' φ s s' hs u u' hPB
  · exact ptK_surjective hn hnU hM₀ hQ hsep' f XU hQU hXU ι hsq' ptZ hrep hcompat ptK hptK S s x
  · exact ptK_injective hn hnU hM₀ hQ f XU hQU hXU ι ptZ hrep ptK hptK S s u u' heq

end HodgeLean.Foundations.Library.Families.WeilModuliU6bProofs

end
