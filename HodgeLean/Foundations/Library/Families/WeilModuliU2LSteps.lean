/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_CerednikDrinfeld_QM_existsUnique_linearMap_forall_eq_pushPt.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_not_mem_finite_faithfullyFlat_symmetric_principalSqrt_away_mul_of_symmetric_principalSqrt_faithfullyFlat_atPrime.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_CerednikDrinfeld_QM_exists_injective_range_iff_isTangentVector.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Definitions/Def_CerednikDrinfeld_QMModuli.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_AlgebraicGeometry_Polarisation_IsSymmetric_pullback_of_isPullback.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_CerednikDrinfeld_QM_existsUnique_linearMap_forall_eq_pushPt.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliW2Defs
public import HodgeLean.Foundations.Library.Families.WeilModuliU2H0Steps
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawBaseChange
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isClosed_of_forall_exists_isOpenImmersion_forall_mem_iff_le
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_isClosedImmersion_locallyOfFinitePresentation_forall_exists_comp_eq_iff_ideal_eq_bot
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback

@[expose] public section

/-! # U2 remainder: the three locus steps reduced to tangent, chart and polarisation inputs

Built reductions of the three  steps of the corrected closed Weil locus (`WeilModuliU2.lean`):
- `weilAction_exists_opens_isClosed_range_subset_iff_trace` (trace locus) from three inputs: the tangent space
  exists at every geometric point (`hT1`), it has dimension `g` (`hT2`), and the tangent trace of `ω` is a regular
  function on an affine open chart around each point of `E` (`hL`). The algebra is built here: on a space of
  dimension `2 sig` with `Φ² + Φ + 1 = 0` and `3` invertible, `tr Φ + sig = (2ζ + 1)(p - sig)` with `p ≤ 2 sig`
  (`trace_add_eq_mul_of_mul_add_add_one`), so with the primes `≤ sig` invertible the trace condition holds exactly
  where `(tr Φ + sig)²` vanishes and fails exactly where `∏_{1 ≤ i ≤ sig} ((tr Φ + sig)² + 3 i²)` vanishes
  (`trace_omega_dichotomy`). The topology is FLT's (`isClosed_of_forall_exists_isOpenImmersion_forall_mem_iff_le`).
- `weilAction_trace_of_rosatiCompatible_of_not_conj` (other involutions) from `hT2` (dimension `0` when `g = 0`) and
  the positivity input `hpos` (a Rosati compatible action over a nonzero ring forces `star` to be the conjugation
  when `g > 0`).
- `weilAction_exists_isClosedImmersion_iff_rosatiCompatible_and_isSymmetric` (Rosati and symmetry locus) from the
  two chart ideals `hsym`, `hros` (on each affine point of `E` the symmetry and the Rosati conditions are cut out by
  finitely generated ideals, compatibly with base change), glued by FLT's
  `Scheme.exists_isClosedImmersion_locallyOfFinitePresentation_forall_exists_comp_eq_iff_ideal_eq_bot`.

The inputs are the six  steps of `WeilModuliU2L.lean`; `WeilModuliU2Proofs.lean` applies the three assemblies
(`exists_opens_isClosed_range_subset_iff_trace_of_steps`, `trace_of_rosatiCompatible_of_not_conj_of_steps`,
`exists_isClosedImmersion_iff_rosatiCompatible_and_isSymmetric_of_steps`) to them.

The tangent map of an endomorphism respecting the group law is built (`existsUnique_linearMap_forall_eq_pushPt`,
adapted from FLT's `CerednikDrinfeld.QM.existsUnique_linearMap_forall_eq_pushPt`, anthropics/fermats-last-theorem at
6e837e75, Apache License 2.0, `P2M/Sol/S_CerednikDrinfeld_QM_existsUnique_linearMap_forall_eq_pushPt.lean`). -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU2LSteps

/-! ### Linear algebra of the type of `ω` -/

/-- An endomorphism with `Φ² + Φ + 1 = 0` on a finite-dimensional space, with a root `ζ` of `X² + X + 1` and
`2ζ + 1 ≠ 0`: `Φ = (2ζ + 1) P + (-1 - ζ)` for the idempotent `P = (Φ - (-1 - ζ)) / (2ζ + 1)`, so
`tr Φ = (2ζ + 1) p + (-1 - ζ) dim V` with `p = rank P ≤ dim V`. Source: Birkenhake–Lange, Complex Abelian
Varieties, 2nd ed. (2004), §9.6 (the type `(r, s)` of an action of an imaginary quadratic field on the tangent
space; citation not checked against the text); Mathlib `LinearMap.IsProj.trace` (checked against Mathlib
source). -/
theorem trace_eq_of_mul_add_add_one {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (Φ : V →ₗ[k] V) (hΦ : ∀ v, Φ (Φ v) + Φ v + v = 0) (ζ : k) (hζ : ζ * ζ + ζ + 1 = 0)
    (hζ' : 2 * ζ + 1 ≠ 0) :
    ∃ p : ℕ, p ≤ Module.finrank k V ∧
      LinearMap.trace k V Φ = (2 * ζ + 1) * (p : k) + (-1 - ζ) * (Module.finrank k V : k) := by
  set c : k := (2 * ζ + 1)⁻¹ with hcdef
  have hc : c * (2 * ζ + 1) = 1 := inv_mul_cancel₀ hζ'
  have hΦ2 : ∀ v, Φ (Φ v) = -Φ v - v := fun v => by
    have h := hΦ v
    rw [add_assoc, add_eq_zero_iff_eq_neg, neg_add'] at h
    exact h
  obtain ⟨P, hPv⟩ : ∃ P : V →ₗ[k] V, ∀ v, P v = c • (Φ v - (-1 - ζ) • v) :=
    ⟨c • (Φ - (-1 - ζ) • LinearMap.id), fun v => rfl⟩
  have hP : IsIdempotentElem P := by
    refine LinearMap.ext fun v => ?_
    show P (P v) = P v
    simp only [hPv, map_smul, map_sub, hΦ2]
    match_scalars <;>
      first
        | linear_combination c * hc
        | linear_combination (-c ^ 2) * hζ + c * (1 + ζ) * hc
  have hdec : Φ = (2 * ζ + 1) • P + (-1 - ζ) • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hPv, LinearMap.id_apply]
    match_scalars <;>
      first
        | linear_combination -hc
        | linear_combination -(1 + ζ) * hc
  have hproj := (LinearMap.isProj_range_iff_isIdempotentElem P).mpr hP
  refine ⟨Module.finrank k (LinearMap.range P), Submodule.finrank_le _, ?_⟩
  conv_lhs => rw [hdec]
  rw [map_add, map_smul, map_smul, hproj.trace, LinearMap.trace_id, smul_eq_mul, smul_eq_mul]

/-- With `dim V = 2 sig`: `tr Φ + sig = (2ζ + 1)(p - sig)` for some `p ≤ 2 sig`. Source: Birkenhake–Lange,
Complex Abelian Varieties, 2nd ed. (2004), §9.6 (citation not checked against the text); the computation of
`trace_eq_of_mul_add_add_one`. -/
theorem trace_add_eq_mul_of_mul_add_add_one {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (sig : ℕ) (hV : Module.finrank k V = 2 * sig)
    (Φ : V →ₗ[k] V) (hΦ : ∀ v, Φ (Φ v) + Φ v + v = 0) (ζ : k) (hζ : ζ * ζ + ζ + 1 = 0)
    (hζ' : 2 * ζ + 1 ≠ 0) :
    ∃ p : ℕ, p ≤ 2 * sig ∧ LinearMap.trace k V Φ + sig = (2 * ζ + 1) * ((p : k) - sig) := by
  obtain ⟨p, hp, htr⟩ := trace_eq_of_mul_add_add_one Φ hΦ ζ hζ hζ'
  refine ⟨p, hV ▸ hp, ?_⟩
  rw [htr, hV]
  push_cast
  ring

/-- A natural number `1 ≤ i ≤ sig` is nonzero in a field where every prime `p ≤ sig` is nonzero.
Source: Mathlib `ringChar.spec`, `CharP.char_is_prime_or_zero` (checked against Mathlib source). -/
theorem natCast_ne_zero_of_le {k : Type} [Field k] (sig : ℕ)
    (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → (p : k) ≠ 0) {i : ℕ} (hi0 : 0 < i) (hi : i ≤ sig) :
    (i : k) ≠ 0 := by
  intro h
  have hdvd : ringChar k ∣ i := (ringChar.spec k i).1 h
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · exact hsig _ hp ((Nat.le_of_dvd hi0 hdvd).trans hi) (ringChar.Nat.cast_ringChar)
  · rw [hp, zero_dvd_iff] at hdvd
    omega

/-- The dichotomy of the type: for `x = (2ζ + 1)(p - sig)` with `p ≤ 2 sig`, `(2ζ + 1)² = -3`, `3 ≠ 0` and the primes
`≤ sig` nonzero, `x ≠ 0` exactly when `∏_{1 ≤ i ≤ sig} (x² + 3 i²) = 0` (`x² = -3 (p - sig)²`). `3` alone is not
enough: the trace condition is `p ≡ sig` modulo the residue characteristic, and `|p - sig| ≤ sig`. -/
theorem ne_zero_iff_prod_eq_zero {k : Type} [Field k] (sig : ℕ) (ζ : k) (hζ : ζ * ζ + ζ + 1 = 0)
    (h3 : (3 : k) ≠ 0) (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → (p : k) ≠ 0) (p : ℕ) (hp : p ≤ 2 * sig) (x : k)
    (hx : x = (2 * ζ + 1) * ((p : k) - sig)) :
    x ≠ 0 ↔ ∏ i ∈ Finset.Icc 1 sig, (x ^ 2 + 3 * (i : k) ^ 2) = 0 := by
  have hsq : (2 * ζ + 1) ^ 2 = -3 := by linear_combination 4 * hζ
  constructor
  · intro hx0
    rw [Finset.prod_eq_zero_iff]
    rcases le_total p sig with hle | hle
    · refine ⟨sig - p, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        refine ⟨?_, by omega⟩
        by_contra h
        have hps : p = sig := by omega
        exact hx0 (by rw [hx, hps, sub_self, mul_zero])
      · rw [hx, Nat.cast_sub hle]
        linear_combination ((p : k) - sig) ^ 2 * hsq
    · refine ⟨p - sig, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        refine ⟨?_, by omega⟩
        by_contra h
        have hps : p = sig := by omega
        exact hx0 (by rw [hx, hps, sub_self, mul_zero])
      · rw [hx, Nat.cast_sub hle]
        linear_combination ((p : k) - sig) ^ 2 * hsq
  · intro hprod hx0
    obtain ⟨i, hi, hzero⟩ := Finset.prod_eq_zero_iff.1 hprod
    rw [Finset.mem_Icc] at hi
    rw [hx0] at hzero
    have hi' := natCast_ne_zero_of_le sig hsig (by omega) hi.2
    have h3i : (3 : k) * (i : k) ^ 2 = 0 := by
      rw [← hzero]
      ring
    rcases mul_eq_zero.1 h3i with h | h
    · exact h3 h
    · exact hi' ((pow_eq_zero_iff two_ne_zero).1 h)

/-- The trace condition of signature `(sig, sig)` for `ω` over an algebraically closed field, as two vanishing
conditions: with `dim V = 2 sig`, `Φ² + Φ + 1 = 0`, `3 ≠ 0` and the primes `≤ sig` nonzero, `tr Φ = -sig` exactly
when `(tr Φ + sig)² = 0`, and `tr Φ ≠ -sig` exactly when `∏_{1 ≤ i ≤ sig} ((tr Φ + sig)² + 3 i²) = 0`. Source:
the lemmas `trace_add_eq_mul_of_mul_add_add_one` and `ne_zero_iff_prod_eq_zero`. -/
theorem trace_omega_dichotomy {k V : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (sig : ℕ) (h3 : (3 : k) ≠ 0) (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → (p : k) ≠ 0)
    (hV : Module.finrank k V = 2 * sig) (Φ : V →ₗ[k] V) (hΦ : ∀ v, Φ (Φ v) + Φ v + v = 0) :
    (LinearMap.trace k V Φ = -(sig : k) ↔ (LinearMap.trace k V Φ + sig) ^ 2 = 0) ∧
      (LinearMap.trace k V Φ ≠ -(sig : k) ↔
        ∏ i ∈ Finset.Icc 1 sig, ((LinearMap.trace k V Φ + sig) ^ 2 + 3 * (i : k) ^ 2) = 0) := by
  obtain ⟨ζ, hζroot⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : k) * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X + Polynomial.C 1)
    (by rw [Polynomial.degree_quadratic one_ne_zero]; exact two_ne_zero)
  have hζ : ζ * ζ + ζ + 1 = 0 := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_mul] at hζroot
    linear_combination hζroot
  have hζ' : 2 * ζ + 1 ≠ 0 := by
    intro h
    apply h3
    linear_combination -(2 * ζ + 1) * h + 4 * hζ
  obtain ⟨p, hp, hx⟩ := trace_add_eq_mul_of_mul_add_add_one sig hV Φ hΦ ζ hζ hζ'
  have hne := ne_zero_iff_prod_eq_zero sig ζ hζ h3 hsig p hp _ hx
  refine ⟨?_, ?_⟩
  · rw [pow_eq_zero_iff two_ne_zero, eq_neg_iff_add_eq_zero]
  · rw [← hne, Ne, Ne, eq_neg_iff_add_eq_zero]

/-! ### Tangent maps of endomorphisms -/

section Tangent

variable {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)}

/-- An endomorphism respecting the group law fixes the unit point.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_CerednikDrinfeld_QM_existsUnique_linearMap_forall_eq_pushPt.lean`, `DiffExists.pushPt_one` (copied,
Apache License 2.0; checked against source). -/
theorem pushPt_one_of_hom (L : RelativeGroupLaw B f) (g : A ⟶ A) (hg : g ≫ f = f)
    (hg_hom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (P Q : SchemeHomOver t f),
      pushPt g hg (L.mul t P Q) = L.mul t (pushPt g hg P) (pushPt g hg Q))
    {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) :
    pushPt g hg (L.one t) = L.one t := by
  let _inst : Group (SchemeHomOver t f) := L.pointGroup t
  have h := hg_hom t (L.one t) (L.one t)
  rw [L.one_mul] at h
  have h' : pushPt g hg (L.one t) * pushPt g hg (L.one t) = pushPt g hg (L.one t) * 1 := by
    rw [mul_one]
    exact h.symm
  exact mul_left_cancel h'

/-- An endomorphism respecting the group law maps tangent vectors to tangent vectors.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_CerednikDrinfeld_QM_existsUnique_linearMap_forall_eq_pushPt.lean`, `DiffExists.isTangentVector_pushPt`
(copied, Apache License 2.0; checked against source). -/
theorem isTangentVector_pushPt (L : RelativeGroupLaw B f) (g : A ⟶ A) (hg : g ≫ f = f)
    (hg_hom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (P Q : SchemeHomOver t f),
      pushPt g hg (L.mul t P Q) = L.mul t (pushPt g hg P) (pushPt g hg Q))
    (k : Type) [Field k] (sk : B →+* k) (P : SchemeHomOver (tangentBase k sk) f) (hP : IsTangentVector L k sk P) :
    IsTangentVector L k sk (pushPt g hg P) := by
  unfold IsTangentVector at hP ⊢
  rw [mapPt_coe, ← Category.assoc, hP, ← mapPt_coe g hg (L.one (geomPoint k sk))]
  exact congrArg Subtype.val (pushPt_one_of_hom L g hg hg_hom (geomPoint k sk))

/-- The tangent map of an endomorphism respecting the group law: a unique linear `Φ` with
`τ (Φ v) = g_* (τ v)`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`CerednikDrinfeld.QM.existsUnique_linearMap_forall_eq_pushPt`
(`Theorems/Thm_CerednikDrinfeld_QM_existsUnique_linearMap_forall_eq_pushPt.lean`; statement and the proof of
`P2M/Sol/S_CerednikDrinfeld_QM_existsUnique_linearMap_forall_eq_pushPt.lean` copied, Apache License 2.0; checked
against source). -/
theorem existsUnique_linearMap_forall_eq_pushPt (L : RelativeGroupLaw B f) (k : Type) [Field k] (sk : B →+* k)
    (V : Type) [AddCommGroup V] [Module k V] (τ : V → SchemeHomOver (tangentBase k sk) f)
    (hinj : Function.Injective τ)
    (hrange : ∀ P, P ∈ Set.range τ ↔ IsTangentVector L k sk P)
    (hadd : ∀ v w, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w))
    (hsmul : ∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1)
    (g : A ⟶ A) (hg : g ≫ f = f)
    (hg_hom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (P Q : SchemeHomOver t f),
      pushPt g hg (L.mul t P Q) = L.mul t (pushPt g hg P) (pushPt g hg Q)) :
    ∃! Φ : V →ₗ[k] V, ∀ v : V, τ (Φ v) = pushPt g hg (τ v) := by
  have hmem : ∀ v : V, pushPt g hg (τ v) ∈ Set.range τ := fun v =>
    (hrange _).2 (isTangentVector_pushPt L g hg hg_hom k sk (τ v) ((hrange _).1 ⟨v, rfl⟩))
  let Φf : V → V := fun v => Classical.choose (hmem v)
  have hΦf : ∀ v, τ (Φf v) = pushPt g hg (τ v) := fun v => Classical.choose_spec (hmem v)
  have hΦ_add : ∀ v w, Φf (v + w) = Φf v + Φf w := fun v w => hinj (by
    rw [hΦf, hadd, hg_hom, ← hΦf, ← hΦf, ← hadd])
  have hΦf' : ∀ v, (τ (Φf v)).1 = (τ v).1 ≫ g := fun v => by rw [hΦf]; rfl
  have hΦ_smul : ∀ (c : k) (v : V), Φf (c • v) = c • Φf v := fun c v => hinj (Subtype.ext (by
    rw [hΦf', hsmul, Category.assoc, ← hΦf', ← hsmul]))
  refine ⟨{ toFun := Φf, map_add' := hΦ_add, map_smul' := hΦ_smul }, hΦf, ?_⟩
  intro Ψ hΨ
  refine LinearMap.ext fun v => hinj ?_
  rw [hΨ v]
  exact (hΦf v).symm

/-- Pushing a point twice is pushing it along the composite.
Source: FLT port, `CerednikDrinfeld.QM.mapPt_coe` (`Definitions/Def_CerednikDrinfeld_QMModuli.lean`; checked
against source). -/
theorem pushPt_pushPt {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of B)} (g₁ g₂ : A ⟶ A) (h₁ : g₁ ≫ f = f)
    (h₂ : g₂ ≫ f = f) (P : SchemeHomOver t f) :
    pushPt g₁ h₁ (pushPt g₂ h₂ P) = pushPt (g₂ ≫ g₁) (by rw [Category.assoc, h₁, h₂]) P :=
  Subtype.ext (by simp only [mapPt_coe, Category.assoc])

/-- `pushPt` along equal endomorphisms.
Source: FLT port, `CerednikDrinfeld.QM.pushPt` (`Definitions/Def_CerednikDrinfeld_QMModuli.lean`; checked against
source). -/
theorem pushPt_congr {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of B)} (g₁ g₂ : A ⟶ A) (h₁ : g₁ ≫ f = f)
    (h₂ : g₂ ≫ f = f) (e : g₁ = g₂) (P : SchemeHomOver t f) : pushPt g₁ h₁ P = pushPt g₂ h₂ P := by
  subst e
  rfl

/-- `pushPt` along the identity.
Source: FLT port, `CerednikDrinfeld.QM.mapPt_coe` (`Definitions/Def_CerednikDrinfeld_QMModuli.lean`; checked
against source). -/
theorem pushPt_id {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of B)} (h : 𝟙 A ≫ f = f) (P : SchemeHomOver t f) :
    pushPt (𝟙 A) h P = P :=
  Subtype.ext (by simp only [mapPt_coe, Category.comp_id])

/-- Two tangent maps of one endomorphism agree (`τ` injective).
Source: FLT, the uniqueness part of `CerednikDrinfeld.QM.existsUnique_linearMap_forall_eq_pushPt` (checked against
source). -/
theorem linearMap_eq_of_pushPt {k : Type} [Field k] {sk : B →+* k} {V : Type} [AddCommGroup V] [Module k V]
    {τ : V → SchemeHomOver (tangentBase k sk) f} (hinj : Function.Injective τ) {g : A ⟶ A} {hg : g ≫ f = f}
    {Φ Ψ : V →ₗ[k] V} (hΦ : ∀ v, τ (Φ v) = pushPt g hg (τ v)) (hΨ : ∀ v, τ (Ψ v) = pushPt g hg (τ v)) :
    Φ = Ψ :=
  LinearMap.ext fun v => hinj ((hΦ v).trans (hΨ v).symm)

end Tangent

/-! ### The trace condition through `ω` -/

section TraceOmega

variable {R' : Type} [CommRing R'] {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
  {L' : RelativeGroupLaw R' f'}

/-- The trace condition of signature `(sig, sig)` for an action of `ℤ[ω]` with involution `star` at one geometric
point `sk` (the inner clause of the U2 statements and of `WeilStructure.act_trace`). Source: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), def:weiltype l.139-141 (checked against source); `WeilModuli.WeilStructure.act_trace`. -/
def TraceCondAt (star : QuadraticAlgebra ℤ (-1) (-1) → QuadraticAlgebra ℤ (-1) (-1)) (sig : ℕ)
    (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L') (k : Type) [Field k] (sk : R' →+* k) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
    (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
    (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
    (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
    (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
    ∀ (x : QuadraticAlgebra ℤ (-1) (-1)) (Φ : V →ₗ[k] V),
      (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
    ∀ m : ℤ, x + star x = (m : QuadraticAlgebra ℤ (-1) (-1)) →
      LinearMap.trace k V Φ = ((sig * m : ℤ) : k)

/-- `ω² + ω + 1 = 0` in `ℤ[ω] = QuadraticAlgebra ℤ (-1) (-1)`.
Source: Mathlib `QuadraticAlgebra.omega_mul_omega_eq_mk` (checked against Mathlib source). -/
theorem omega_mul_omega_add_omega_add_one :
    (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-1) (-1)) * QuadraticAlgebra.omega + QuadraticAlgebra.omega + 1 =
      0 := by
  ext <;> simp [QuadraticAlgebra.omega_mul_omega_eq_mk, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- The tangent map of `ω` satisfies `Φ² + Φ + 1 = 0`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), def:weiltype l.139-141 (`K` acts on the tangent
space; checked against source); `WeilAction.act_mul`, `WeilAction.act_add`. -/
theorem tangent_omega_mul_add_add_one (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L')
    {k : Type} [Field k] {sk : R' →+* k} {V : Type} [AddCommGroup V] [Module k V]
    {τ : V → SchemeHomOver (tangentBase k sk) f'} (hinj : Function.Injective τ)
    (hadd : ∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w))
    (hex : ∀ x : QuadraticAlgebra ℤ (-1) (-1),
      ∃ Φ : V →ₗ[k] V, ∀ v, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v))
    (Φω : V →ₗ[k] V)
    (hΦω : ∀ v, τ (Φω v) = pushPt (i'.act QuadraticAlgebra.omega) (i'.act_over QuadraticAlgebra.omega) (τ v)) :
    ∀ v, Φω (Φω v) + Φω v + v = 0 := by
  choose Ψf hΨf using hex
  have hΨadd : ∀ x y, Ψf (x + y) = Ψf x + Ψf y := fun x y => LinearMap.ext fun v => hinj (by
    rw [LinearMap.add_apply, hadd, hΨf, hΨf, hΨf]
    exact i'.act_add x y (tangentBase k sk) (τ v))
  have hΨ1 : Ψf 1 = LinearMap.id := LinearMap.ext fun v => hinj (by
    rw [hΨf, LinearMap.id_apply]
    exact (pushPt_congr _ _ _ (Category.id_comp _) i'.act_one _).trans (pushPt_id _ _))
  have hΨω : Ψf QuadraticAlgebra.omega = Φω := linearMap_eq_of_pushPt hinj (hΨf _) hΦω
  have hΨ0 : Ψf 0 = 0 := by
    have h := hΨadd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  intro v
  have hsq : Φω (Φω v) = Ψf (QuadraticAlgebra.omega * QuadraticAlgebra.omega) v := hinj (by
    rw [hΦω, hΦω, hΨf, pushPt_pushPt]
    exact pushPt_congr _ _ _ _ (i'.act_mul _ _).symm _)
  have e : Ψf (QuadraticAlgebra.omega * QuadraticAlgebra.omega) + Ψf QuadraticAlgebra.omega + Ψf 1 = 0 := by
    rw [← hΨadd, ← hΨadd, omega_mul_omega_add_omega_add_one, hΨ0]
  have ev := LinearMap.congr_fun e v
  rw [LinearMap.add_apply, LinearMap.add_apply, hΨω, hΨ1, LinearMap.id_apply, LinearMap.zero_apply] at ev
  rw [hsq]
  exact ev

/-- At one geometric point and one tangent space of dimension `2 sig`, the trace condition for the conjugation of
`ℤ[ω]` (all `x`) is `tr Φ_ω = -sig`: `Φ_x = re x + im x · Φ_ω` and `x + x̄ = 2 re x - im x`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), def:weiltype l.139-141 (both embeddings of `K`
with multiplicity `n`; checked against source); Mathlib `QuadraticAlgebra.re_smul_add_im_smul`,
`QuadraticAlgebra.re_star` (checked against Mathlib source). -/
theorem traceCond_iff_trace_omega (sig : ℕ) (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L')
    {k : Type} [Field k] {sk : R' →+* k} {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {τ : V → SchemeHomOver (tangentBase k sk) f'} (hinj : Function.Injective τ)
    (hadd : ∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w))
    (hV : Module.finrank k V = 2 * sig)
    (hex : ∀ x : QuadraticAlgebra ℤ (-1) (-1),
      ∃ Φ : V →ₗ[k] V, ∀ v, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v))
    (Φω : V →ₗ[k] V)
    (hΦω : ∀ v, τ (Φω v) = pushPt (i'.act QuadraticAlgebra.omega) (i'.act_over QuadraticAlgebra.omega) (τ v)) :
    (∀ (x : QuadraticAlgebra ℤ (-1) (-1)) (Φ : V →ₗ[k] V),
        (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
      ∀ m : ℤ, x + Star.star x = (m : QuadraticAlgebra ℤ (-1) (-1)) →
        LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ↔
      LinearMap.trace k V Φω = -(sig : k) := by
  choose Ψf hΨf using hex
  have hΨadd : ∀ x y, Ψf (x + y) = Ψf x + Ψf y := fun x y => LinearMap.ext fun v => hinj (by
    rw [LinearMap.add_apply, hadd, hΨf, hΨf, hΨf]
    exact i'.act_add x y (tangentBase k sk) (τ v))
  let Ψ : QuadraticAlgebra ℤ (-1) (-1) →+ (V →ₗ[k] V) := AddMonoidHom.mk' Ψf hΨadd
  have hΨ1 : Ψf 1 = LinearMap.id := LinearMap.ext fun v => hinj (by
    rw [hΨf, LinearMap.id_apply]
    exact (pushPt_congr _ _ _ (Category.id_comp _) i'.act_one _).trans (pushPt_id _ _))
  have hΨω : Ψf QuadraticAlgebra.omega = Φω := linearMap_eq_of_pushPt hinj (hΨf _) hΦω
  have htrace : ∀ x : QuadraticAlgebra ℤ (-1) (-1), LinearMap.trace k V (Ψf x) =
      (x.re : k) * ((2 * sig : ℕ) : k) + (x.im : k) * LinearMap.trace k V Φω := by
    intro x
    have hx : Ψf x = x.re • LinearMap.id + x.im • Φω := by
      have h1 : Ψ (x.re • 1 + x.im • QuadraticAlgebra.omega) = x.re • Ψ 1 + x.im • Ψ QuadraticAlgebra.omega := by
        rw [map_add, map_zsmul, map_zsmul]
      rw [QuadraticAlgebra.re_smul_add_im_smul] at h1
      change Ψf x = _ at h1
      rw [h1]
      change x.re • Ψf 1 + x.im • Ψf QuadraticAlgebra.omega = _
      rw [hΨ1, hΨω]
    rw [hx, map_add, map_zsmul, map_zsmul, LinearMap.trace_id, hV, zsmul_eq_mul, zsmul_eq_mul]
  constructor
  · intro H
    have hm : (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-1) (-1)) + Star.star QuadraticAlgebra.omega =
        ((-1 : ℤ) : QuadraticAlgebra ℤ (-1) (-1)) := by
      ext <;> simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    rw [H QuadraticAlgebra.omega Φω hΦω (-1) hm]
    push_cast
    ring
  · intro H x Φ hΦ m hm
    have hΦx : Φ = Ψf x := linearMap_eq_of_pushPt hinj hΦ (hΨf x)
    have hre := congrArg QuadraticAlgebra.re hm
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_star, QuadraticAlgebra.re_intCast, Int.cast_id] at hre
    rw [hΦx, htrace, H, ← hre]
    push_cast
    ring

end TraceOmega

/-! ### Realizations through points of `E` and charts -/

section Realization

/-- Every point of a scheme is the image of a geometric point over an algebraically closed field.
Source: Mathlib `AlgebraicGeometry.Scheme.fromSpecResidueField_apply`, `AlgebraicClosure.isAlgClosed` (checked
against Mathlib source). -/
theorem exists_isAlgClosed_base_eq (Y : Scheme.{0}) (y : Y) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (s : Spec (CommRingCat.of k) ⟶ Y), ∀ pt, s.base pt = y := by
  refine ⟨AlgebraicClosure (Y.residueField y), inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) (AlgebraicClosure (Y.residueField y)))) ≫
      Y.fromSpecResidueField y, fun pt => ?_⟩
  exact Scheme.fromSpecResidueField_apply y _

/-- Every prime of a ring is the image of a geometric point over an algebraically closed field.
Source: `exists_isAlgClosed_base_eq`; Mathlib `AlgebraicGeometry.Spec.map_preimage` (checked against Mathlib
source). -/
theorem exists_isAlgClosed_ringHom_base_eq (R' : Type) [CommRing R'] (q : Spec (CommRingCat.of R')) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (sk : R' →+* k),
      ∀ pt, (Spec.map (CommRingCat.ofHom sk)).base pt = q := by
  obtain ⟨k, _, _, s, hs⟩ := exists_isAlgClosed_base_eq (Spec (CommRingCat.of R')) q
  refine ⟨k, inferInstance, inferInstance, (Spec.preimage s).hom, fun pt => ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  exact hs pt

/-- A geometric point landing in the image of an affine open immersion factors through it.
Source: Mathlib `AlgebraicGeometry.IsOpenImmersion.lift_fac`, `AlgebraicGeometry.Spec.map_preimage` (checked against
Mathlib source). -/
theorem exists_ringHom_spec_comp_eq {E : Scheme.{0}} {S k : Type} [CommRing S] [Field k]
    (ι : Spec (CommRingCat.of S) ⟶ E) [IsOpenImmersion ι] (y : Spec (CommRingCat.of k) ⟶ E)
    (pt : Spec (CommRingCat.of k)) (hy : y.base pt ∈ Set.range ι.base) :
    ∃ σ : S →+* k, Spec.map (CommRingCat.ofHom σ) ≫ ι = y := by
  have H : Set.range y.base ⊆ Set.range ι.base := by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q pt]
    exact hy
  refine ⟨(Spec.preimage (IsOpenImmersion.lift ι y H)).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  exact IsOpenImmersion.lift_fac ι y H

/-- If `Spec σ ≫ ι = y` with `ι` an open immersion and `y` hits `ι(𝔮)`, then `𝔮` is the kernel of `σ`.
Source: Mathlib `AlgebraicGeometry.Spec.map_base`, `AlgebraicGeometry.default_asIdeal`,
`AlgebraicGeometry.IsOpenImmersion.isOpenEmbedding` (checked against Mathlib source). -/
theorem mem_iff_of_spec_comp_eq {E : Scheme.{0}} {S k : Type} [CommRing S] [Field k]
    (ι : Spec (CommRingCat.of S) ⟶ E) [IsOpenImmersion ι] (σ : S →+* k)
    (y : Spec (CommRingCat.of k) ⟶ E) (hσ : Spec.map (CommRingCat.ofHom σ) ≫ ι = y)
    (pt : Spec (CommRingCat.of k)) (𝔮 : PrimeSpectrum S) (h𝔮 : y.base pt = ι.base 𝔮) (a : S) :
    a ∈ 𝔮.asIdeal ↔ σ a = 0 := by
  have h1 : ι.base ((Spec.map (CommRingCat.ofHom σ)).base pt) = ι.base 𝔮 := by
    rw [← h𝔮, ← hσ]
    rfl
  have h2 := ι.isOpenEmbedding.injective h1
  rw [← h2, Subsingleton.elim pt default]
  show a ∈ Ideal.comap σ (⊥ : Ideal k) ↔ σ a = 0
  rw [Ideal.mem_comap, Ideal.mem_bot]

variable {O : Type} [CommRing O] {g d n : ℕ} {R : Type} [CommRing R]

/-- The base change of the group law of `X` along `R → S` is a group pullback.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the lemma `isGroupPullback_baseChange` of the
solution of `AlgebraicGeometry.PolarisedAbelianScheme.exists_opens_isClosed_range_subset_iff_trace` (checked against
source); ported `GoodReductionJacobian.RelativeGroupLaw.baseChange_mul`. -/
theorem isGroupPullback_baseChange (X : PolarisedAbelianScheme g d n R) {S : Type} [CommRing S] (ρ : R →+* S) :
    IsGroupPullback ρ X.L (X.L.baseChange (Spec.map (CommRingCat.ofHom ρ)))
      (pullback.fst X.f (Spec.map (CommRingCat.ofHom ρ))) :=
  ⟨IsPullback.of_hasPullback _ _, fun t' P Q => by
    rw [RelativeGroupLaw.baseChange_mul, RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst]
    rfl⟩

/-- Every affine point of a representing scheme `E` is the classifying map of an action on the base change.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the realization step (`actOf`, from
`cl_surjective`) of the solution of `AlgebraicGeometry.PolarisedAbelianScheme.exists_opens_isClosed_range_subset_iff_trace`
(checked against source). -/
theorem exists_weilAction_cl_eq (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0})
    (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl) {S : Type} [CommRing S] (s : Spec (CommRingCat.of S) ⟶ E) :
    ∃ (ρ : R →+* S) (i' : WeilAction O (pullback.snd X.f (Spec.map (CommRingCat.ofHom ρ)))
        (X.L.baseChange (Spec.map (CommRingCat.ofHom ρ)))),
      (cl S ρ _ _ (isGroupPullback_baseChange X ρ) i').1 = s := by
  have hs : s ≫ πE = Spec.map (CommRingCat.ofHom (Spec.preimage (s ≫ πE)).hom) := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨i', hi'⟩ := hE.cl_surjective S (Spec.preimage (s ≫ πE)).hom _ _
    (isGroupPullback_baseChange X (Spec.preimage (s ≫ πE)).hom) ⟨s, hs⟩
  exact ⟨_, i', congrArg Subtype.val hi'⟩

/-- Every point of `E` is hit by the classifying map of an action over an algebraically closed field.
Source: `exists_isAlgClosed_base_eq`, `exists_weilAction_cl_eq`. -/
theorem exists_weilAction_base_eq (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0})
    (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl) (e : E) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (ρ : R →+* k)
      (i' : WeilAction O (pullback.snd X.f (Spec.map (CommRingCat.ofHom ρ)))
        (X.L.baseChange (Spec.map (CommRingCat.ofHom ρ)))),
      ∀ pt, (Spec.map (CommRingCat.ofHom (RingHom.id k)) ≫
        (cl k ρ _ _ (isGroupPullback_baseChange X ρ) i').1).base pt = e := by
  obtain ⟨k, _, _, s, hs⟩ := exists_isAlgClosed_base_eq E e
  obtain ⟨ρ, i', hi'⟩ := exists_weilAction_cl_eq X E πE cl hE s
  refine ⟨k, inferInstance, inferInstance, ρ, i', fun pt => ?_⟩
  rw [hi', CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  exact hs pt

/-- The tangent space of a group pullback of `X` at a geometric point has dimension `g` (from the dimension input
`hT2`, smoothness of `X.f` and base change).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`CerednikDrinfeld.QM.finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension` (checked against source);
Mathlib `MorphismProperty.IsStableUnderBaseChange.of_isPullback` (checked against Mathlib source). -/
theorem finrank_eq_of_isGroupPullback
    (hT2 : ∀ {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
      (n : ℕ) [SmoothOfRelativeDimension n f] (k : Type) [Field k] (sk : S →+* k)
      (V : Type) [AddCommGroup V] [Module k V] (τ : V → SchemeHomOver (tangentBase k sk) f),
      Function.Injective τ →
      (∀ P : SchemeHomOver (tangentBase k sk) f, P ∈ Set.range τ ↔ IsTangentVector L k sk P) →
      (∀ v w : V, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) →
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
      Module.finrank k V = n)
    (X : PolarisedAbelianScheme g d n R) {R' : Type} [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}}
    {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A)
    (hg : IsGroupPullback φ X.L L' g') (k : Type) [Field k] (sk : R' →+* k)
    (V : Type) [AddCommGroup V] [Module k V] (τ : V → SchemeHomOver (tangentBase k sk) f')
    (hinj : Function.Injective τ)
    (hrange : ∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P)
    (hadd : ∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w))
    (hsmul : ∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) :
    Module.finrank k V = g := by
  obtain ⟨hpb, -⟩ := hg
  have hX : SmoothOfRelativeDimension g X.f := WeilModuliU2H0Steps.smoothOfRelativeDimension X
  have : SmoothOfRelativeDimension g f' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @SmoothOfRelativeDimension g) hpb hX
  exact hT2 L' g k sk V τ hinj hrange hadd hsmul

end Realization

/-! ### The trace locus -/

section TraceLocus

variable {g d n : ℕ} {R : Type} [CommRing R]

/-- At a geometric point where the tangent trace of `ω` is `c` on every tangent space, the trace condition holds
exactly when `(c + sig)² = 0` and fails exactly when `∏_{1 ≤ i ≤ sig} ((c + sig)² + 3 i²) = 0`. Source: the
lemmas `traceCond_iff_trace_omega`, `trace_omega_dichotomy`, `finrank_eq_of_isGroupPullback`. -/
theorem traceCondAt_iff_of_trace_omega_eq
    (hT1 : ∀ {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
      (k : Type) [Field k] (sk : B →+* k),
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (τ : V → SchemeHomOver (tangentBase k sk) f),
        Function.Injective τ ∧
        (∀ P, P ∈ Set.range τ ↔ IsTangentVector L k sk P) ∧
        (∀ v w, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) ∧
        (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1))
    (hT2 : ∀ {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
      (n : ℕ) [SmoothOfRelativeDimension n f] (k : Type) [Field k] (sk : S →+* k)
      (V : Type) [AddCommGroup V] [Module k V] (τ : V → SchemeHomOver (tangentBase k sk) f),
      Function.Injective τ →
      (∀ P : SchemeHomOver (tangentBase k sk) f, P ∈ Set.range τ ↔ IsTangentVector L k sk P) →
      (∀ v w : V, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) →
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
      Module.finrank k V = n)
    (sig : ℕ) (hgsig : g = 2 * sig) (hsig0 : 0 < sig) (X : PolarisedAbelianScheme g d n R)
    {R' : Type} [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
    (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
    (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L') (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
    (h3 : (3 : k) ≠ 0) (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → (p : k) ≠ 0) (c : k)
    (hc : ∀ (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
      (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
      (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
      (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
      ∀ Φ : V →ₗ[k] V,
        (∀ v : V, τ (Φ v) = pushPt (i'.act QuadraticAlgebra.omega) (i'.act_over QuadraticAlgebra.omega) (τ v)) →
        LinearMap.trace k V Φ = c) :
    (TraceCondAt Star.star sig i' k sk ↔ (c + sig) ^ 2 = 0) ∧
      (¬ TraceCondAt Star.star sig i' k sk ↔ ∏ i ∈ Finset.Icc 1 sig, ((c + sig) ^ 2 + 3 * (i : k) ^ 2) = 0) := by
  -- on every tangent space the condition is `c = -sig`
  have key : ∀ (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
      (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
      (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
      (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
      Module.finrank k V = 2 * sig ∧
      ∃ Φω : V →ₗ[k] V,
        (∀ v, Φω (Φω v) + Φω v + v = 0) ∧ LinearMap.trace k V Φω = c ∧
        ((∀ (x : QuadraticAlgebra ℤ (-1) (-1)) (Φ : V →ₗ[k] V),
          (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
          ∀ m : ℤ, x + Star.star x = (m : QuadraticAlgebra ℤ (-1) (-1)) →
            LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ↔ c = -(sig : k)) := by
    intro V _ _ _ τ hinj hrange hadd hsmul
    have hV : Module.finrank k V = 2 * sig := by
      rw [finrank_eq_of_isGroupPullback hT2 X φ L' g' hg k sk V τ hinj hrange hadd hsmul, hgsig]
    have hex : ∀ x : QuadraticAlgebra ℤ (-1) (-1),
        ∃ Φ : V →ₗ[k] V, ∀ v, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v) := fun x =>
      (existsUnique_linearMap_forall_eq_pushPt L' k sk V τ hinj hrange hadd hsmul (i'.act x) (i'.act_over x)
        (fun t P Q => i'.act_hom x t P Q)).exists
    obtain ⟨Φω, hΦω⟩ := hex QuadraticAlgebra.omega
    have htr : LinearMap.trace k V Φω = c := hc V τ hinj hrange hadd hsmul Φω hΦω
    refine ⟨hV, Φω, tangent_omega_mul_add_add_one i' hinj hadd hex Φω hΦω, htr, ?_⟩
    rw [← htr]
    exact traceCond_iff_trace_omega sig i' hinj hadd hV hex Φω hΦω
  obtain ⟨V₀, _, _, τ₀, hinj₀, hrange₀, hadd₀, hsmul₀⟩ := hT1 L' k sk
  have hV₀ : Module.finrank k V₀ = 2 * sig := by
    rw [finrank_eq_of_isGroupPullback hT2 X φ L' g' hg k sk V₀ τ₀ hinj₀ hrange₀ hadd₀ hsmul₀, hgsig]
  have : Module.Finite k V₀ := Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, Φω, hΦ, htr, -⟩ := key V₀ τ₀ hinj₀ hrange₀ hadd₀ hsmul₀
  have hdich := trace_omega_dichotomy sig h3 hsig hV₀ Φω hΦ
  rw [htr] at hdich
  have hTC : TraceCondAt Star.star sig i' k sk ↔ c = -(sig : k) := by
    constructor
    · intro H
      exact ((key V₀ τ₀ hinj₀ hrange₀ hadd₀ hsmul₀).2.choose_spec.2.2.1 (H V₀ τ₀ hinj₀ hrange₀ hadd₀ hsmul₀))
    · intro H V _ _ _ τ hinj hrange hadd hsmul
      exact ((key V τ hinj hrange hadd hsmul).2.choose_spec.2.2).2 H
  rw [hTC]
  exact ⟨hdich.1, hdich.2⟩


/-- (A1) assembled: the trace locus is open and closed, from the tangent inputs `hT1`, `hT2` and the chart input
`hL` (the tangent trace of `ω` is a regular function `t` on an affine open chart around each point of `E`). The locus
`W` is the set of points through which every geometric realization satisfies the trace condition; on a chart it is
`V((t + sig)²)` and its complement is `V(∏_{1 ≤ i ≤ sig} ((t + sig)² + 3 i²))` (`traceCondAt_iff_of_trace_omega_eq`),
so both are closed by FLT's `isClosed_of_forall_exists_isOpenImmersion_forall_mem_iff_le`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the solution of Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.exists_opens_isClosed_range_subset_iff_trace` (its topology step through
`isClosed_specialLocus`; checked against source), adapted to the trace of `ω` and the two vanishing conditions. -/
theorem exists_opens_isClosed_range_subset_iff_trace_of_steps
    (hT1 : ∀ {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
      (k : Type) [Field k] (sk : B →+* k),
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (τ : V → SchemeHomOver (tangentBase k sk) f),
        Function.Injective τ ∧
        (∀ P, P ∈ Set.range τ ↔ IsTangentVector L k sk P) ∧
        (∀ v w, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) ∧
        (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1))
    (hT2 : ∀ {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
      (n : ℕ) [SmoothOfRelativeDimension n f] (k : Type) [Field k] (sk : S →+* k)
      (V : Type) [AddCommGroup V] [Module k V] (τ : V → SchemeHomOver (tangentBase k sk) f),
      Function.Injective τ →
      (∀ P : SchemeHomOver (tangentBase k sk) f, P ∈ Set.range τ ↔ IsTangentVector L k sk P) →
      (∀ v w : V, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) →
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
      Module.finrank k V = n)
    (sig : ℕ) (hgsig : g = 2 * sig) (R : Type) [CommRing R] (h3 : IsUnit (3 : R))
    (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → IsUnit ((p : ℕ) : R))
    (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ (-1) (-1)) X.L E πE cl)
    (hL : ∀ e : E, ∃ (S : Type) (_ : CommRing S) (ι : Spec (CommRingCat.of S) ⟶ E) (_ : IsOpenImmersion ι) (t : S),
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
            LinearMap.trace k V Φ = σ t) :
    ∃ U : E.Opens, IsClosed (U : Set E) ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L'),
        (Set.range (cl R' φ L' g' hg i').1.base ⊆ (U : Set E) ↔
          (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : QuadraticAlgebra ℤ (-1) (-1)) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + Star.star x = (m : QuadraticAlgebra ℤ (-1) (-1)) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k))) := by
  rcases Nat.eq_zero_or_pos sig with hs0 | hs0
  · -- `sig = 0`: the tangent spaces are zero and the condition holds everywhere
    subst hs0
    refine ⟨⊤, by rw [TopologicalSpace.Opens.coe_top]; exact isClosed_univ, ?_⟩
    intro R' _ φ A' f' L' g' hg i'
    refine iff_of_true (by rw [TopologicalSpace.Opens.coe_top]; exact Set.subset_univ _) ?_
    intro k _ _ sk V _ _ _ τ hinj hrange hadd hsmul x Φ hΦ m hm
    have hV : Module.finrank k V = 0 := by
      rw [finrank_eq_of_isGroupPullback hT2 X φ L' g' hg k sk V τ hinj hrange hadd hsmul, hgsig]
    have hz := finrank_zero_iff_forall_zero.mp hV
    rw [show Φ = 0 from LinearMap.ext fun v => hz _, map_zero]
    simp only [Nat.cast_zero, zero_mul, Int.cast_zero]
  have h3k : ∀ {R' : Type} [CommRing R'] (φ : R →+* R') {k : Type} [Field k] (sk : R' →+* k), (3 : k) ≠ 0 := by
    intro R' _ φ k _ sk
    have h := (h3.map (sk.comp φ)).ne_zero
    rwa [map_ofNat] at h
  have hsigk : ∀ {R' : Type} [CommRing R'] (φ : R →+* R') {k : Type} [Field k] (sk : R' →+* k) (p : ℕ),
      p.Prime → p ≤ sig → (p : k) ≠ 0 := by
    intro R' _ φ k _ sk p hp hle
    have h := ((hsig p hp hle).map (sk.comp φ)).ne_zero
    rwa [map_natCast] at h
  -- the locus: every geometric realization through the point satisfies the trace condition
  obtain ⟨W, hW⟩ : ∃ W : Set E, ∀ e, e ∈ W ↔ ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}}
      {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A)
      (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L')
      (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k),
      (∃ pt, (Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1).base pt = e) →
      TraceCondAt Star.star sig i' k sk :=
    ⟨{e | ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}}
      {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A)
      (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L')
      (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k),
      (∃ pt, (Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1).base pt = e) →
      TraceCondAt Star.star sig i' k sk}, fun e => Iff.rfl⟩
  -- on a chart, the condition at a realization through `ι 𝔮` is read off from `𝔮`
  have hloc : ∀ e : E, ∃ (S : Type) (_ : CommRing S) (ι : Spec (CommRingCat.of S) ⟶ E) (_ : IsOpenImmersion ι)
      (t : S), e ∈ Set.range ι.base ∧ ∀ (𝔮 : PrimeSpectrum S) (R' : Type) [CommRing R'] (φ : R →+* R')
        {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L')
        (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k),
        (∃ pt, (Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1).base pt = ι.base 𝔮) →
        (TraceCondAt Star.star sig i' k sk ↔ (t + sig) ^ 2 ∈ 𝔮.asIdeal) ∧
        (¬ TraceCondAt Star.star sig i' k sk ↔
          ∏ i ∈ Finset.Icc 1 sig, ((t + sig) ^ 2 + 3 * (i : S) ^ 2) ∈ 𝔮.asIdeal) := by
    intro e
    obtain ⟨S, _, ι, _, t, he, hS⟩ := hL e
    refine ⟨S, inferInstance, ι, inferInstance, t, he, ?_⟩
    intro 𝔮 R' _ φ A' f' L' g' hg i' k _ _ sk ⟨pt, hpt⟩
    obtain ⟨σ, hσ⟩ := exists_ringHom_spec_comp_eq ι
      (Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1) pt ⟨𝔮, hpt.symm⟩
    have hmem := mem_iff_of_spec_comp_eq ι σ _ hσ pt 𝔮 hpt
    have hK := traceCondAt_iff_of_trace_omega_eq hT1 hT2 sig hgsig hs0 X φ L' g' hg i' k sk (h3k φ sk)
      (hsigk φ sk) (σ t) (hS R' φ L' g' hg i' k sk σ hσ)
    rw [hmem, hmem]
    simp only [map_prod, map_add, map_pow, map_mul, map_natCast, map_ofNat]
    exact hK
  -- membership in `W` and in its complement on a chart
  have hchart : ∀ e : E, ∃ (S : Type) (_ : CommRing S) (ι : Spec (CommRingCat.of S) ⟶ E) (_ : IsOpenImmersion ι)
      (t : S), e ∈ Set.range ι.base ∧ ∀ 𝔮 : PrimeSpectrum S,
        (ι.base 𝔮 ∈ W ↔ (t + sig) ^ 2 ∈ 𝔮.asIdeal) ∧
        (ι.base 𝔮 ∈ Wᶜ ↔ ∏ i ∈ Finset.Icc 1 sig, ((t + sig) ^ 2 + 3 * (i : S) ^ 2) ∈ 𝔮.asIdeal) := by
    intro e
    obtain ⟨S, _, ι, _, t, he, core⟩ := hloc e
    refine ⟨S, inferInstance, ι, inferInstance, t, he, fun 𝔮 => ?_⟩
    obtain ⟨k, _, _, ρ, i', hi'⟩ := exists_weilAction_base_eq X E πE cl hE (ι.base 𝔮)
    have hc := core 𝔮 k ρ _ _ (isGroupPullback_baseChange X ρ) i' k (RingHom.id k) ⟨default, hi' default⟩
    refine ⟨⟨fun hin => hc.1.1 ((hW _).1 hin k ρ _ _ (isGroupPullback_baseChange X ρ) i' k (RingHom.id k)
      ⟨default, hi' default⟩), fun hm => (hW _).2 fun R'' _ φ'' A'' f'' L'' g'' hg'' i'' k' _ _ sk' hpt' =>
        ((core 𝔮 R'' φ'' L'' g'' hg'' i'' k' sk' hpt').1).2 hm⟩, ⟨fun hout => ?_, fun hprod hin => ?_⟩⟩
    · by_contra hprod
      refine hout ((hW _).2 fun R'' _ φ'' A'' f'' L'' g'' hg'' i'' k' _ _ sk' hpt' => ?_)
      by_contra hTC
      exact hprod (((core 𝔮 R'' φ'' L'' g'' hg'' i'' k' sk' hpt').2).1 hTC)
    · exact (hc.2.2 hprod) ((hW _).1 hin k ρ _ _ (isGroupPullback_baseChange X ρ) i' k (RingHom.id k)
        ⟨default, hi' default⟩)
  have hWcl : IsClosed W := isClosed_of_forall_exists_isOpenImmersion_forall_mem_iff_le W fun e => by
    obtain ⟨S, _, ι, _, t, he, h⟩ := hchart e
    exact ⟨S, inferInstance, ι, inferInstance, Ideal.span {(t + sig) ^ 2}, he,
      fun 𝔮 => (h 𝔮).1.trans (Ideal.span_singleton_le_iff_mem _).symm⟩
  have hWop : IsClosed Wᶜ := isClosed_of_forall_exists_isOpenImmersion_forall_mem_iff_le Wᶜ fun e => by
    obtain ⟨S, _, ι, _, t, he, h⟩ := hchart e
    exact ⟨S, inferInstance, ι, inferInstance,
      Ideal.span {∏ i ∈ Finset.Icc 1 sig, ((t + sig) ^ 2 + 3 * (i : S) ^ 2)}, he,
      fun 𝔮 => (h 𝔮).2.trans (Ideal.span_singleton_le_iff_mem _).symm⟩
  refine ⟨⟨W, isClosed_compl_iff.mp hWop⟩, hWcl, ?_⟩
  intro R' _ φ A' f' L' g' hg i'
  show Set.range (cl R' φ L' g' hg i').1.base ⊆ W ↔
    ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k), TraceCondAt Star.star sig i' k sk
  constructor
  · intro hsub k _ _ sk
    exact (hW _).1 (hsub ⟨(Spec.map (CommRingCat.ofHom sk)).base default, rfl⟩) R' φ L' g' hg i' k sk
      ⟨default, rfl⟩
  · rintro hTC _ ⟨q, rfl⟩
    obtain ⟨S, _, ι, _, t, ⟨𝔮, h𝔮⟩, core⟩ := hloc ((cl R' φ L' g' hg i').1.base q)
    obtain ⟨k, _, _, sk, hsk⟩ := exists_isAlgClosed_ringHom_base_eq R' q
    have hpt : ∃ pt, (Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1).base pt = ι.base 𝔮 :=
      ⟨default, (congrArg (cl R' φ L' g' hg i').1.base (hsk default)).trans h𝔮.symm⟩
    have hm := ((core 𝔮 R' φ L' g' hg i' k sk hpt).1).1 (hTC k sk)
    refine (hW _).2 fun R'' _ φ'' A'' f'' L'' g'' hg'' i'' k' _ _ sk' ⟨pt', hpt'⟩ => ?_
    exact ((core 𝔮 R'' φ'' L'' g'' hg'' i'' k' sk' ⟨pt', hpt'.trans h𝔮.symm⟩).1).2 hm

/-- (A3) assembled: for `star` other than the conjugation, Rosati compatibility gives the trace condition, from the
dimension input `hT2` (when `g = 0` the tangent spaces are zero) and the positivity input `hpos` (when `g > 0` a
Rosati compatible action over a nonzero ring forces `star` to be the conjugation; a geometric point makes the ring
nonzero).
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Grundlehren 302, §5.1, Thm. 5.1.8 (the Rosati
involution is positive; checked against source); Mumford, Abelian Varieties, 2nd ed. (1974), §21,
Thm. 1 (citation not checked against the text). -/
theorem trace_of_rosatiCompatible_of_not_conj_of_steps
    (hT2 : ∀ {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
      (n : ℕ) [SmoothOfRelativeDimension n f] (k : Type) [Field k] (sk : S →+* k)
      (V : Type) [AddCommGroup V] [Module k V] (τ : V → SchemeHomOver (tangentBase k sk) f),
      Function.Injective τ →
      (∀ P : SchemeHomOver (tangentBase k sk) f, P ∈ Set.range τ ↔ IsTangentVector L k sk P) →
      (∀ v w : V, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) →
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
      Module.finrank k V = n)
    (hpos : ∀ (star : QuadraticAlgebra ℤ (-1) (-1) → QuadraticAlgebra ℤ (-1) (-1)) {g d n : ℕ}, 0 < g →
      ∀ (R : Type) [CommRing R] (X : PolarisedAbelianScheme g d n R)
        (R' : Type) [CommRing R'] [Nontrivial R'] (φ : R →+* R') {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A),
        IsGroupPullback φ X.L L' g' → ∀ i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L',
        Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star →
        ∀ x : QuadraticAlgebra ℤ (-1) (-1), star x = Star.star x)
    (star : QuadraticAlgebra ℤ (-1) (-1) → QuadraticAlgebra ℤ (-1) (-1))
    (hstar : ¬ ∀ x : QuadraticAlgebra ℤ (-1) (-1), star x = Star.star x)
    (sig : ℕ) (hgsig : g = 2 * sig) (R : Type) [CommRing R] (X : PolarisedAbelianScheme g d n R)
    (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
    (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
    (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L')
    (hros : Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star) :
    (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
        (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
        (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
        (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
        (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
        (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
        ∀ (x : QuadraticAlgebra ℤ (-1) (-1)) (Φ : V →ₗ[k] V),
          (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
        ∀ m : ℤ, x + star x = (m : QuadraticAlgebra ℤ (-1) (-1)) →
          LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) := by
  intro k _ _ sk V _ _ _ τ hinj hrange hadd hsmul x Φ hΦ m hm
  rcases Nat.eq_zero_or_pos g with hg0 | hg0
  · have hV : Module.finrank k V = 0 :=
      (finrank_eq_of_isGroupPullback hT2 X φ L' g' hg k sk V τ hinj hrange hadd hsmul).trans hg0
    have hs0 : sig = 0 := by omega
    have hz := finrank_zero_iff_forall_zero.mp hV
    rw [show Φ = 0 from LinearMap.ext fun v => hz _, map_zero, hs0]
    simp only [Nat.cast_zero, zero_mul, Int.cast_zero]
  · have : Nontrivial R' := sk.domain_nontrivial
    exact absurd (hpos star hg0 R X R' φ L' g' hg i' hros) hstar

end TraceLocus

/-! ### The Rosati and symmetry locus -/

section PolLocus

variable {g d n : ℕ} {R : Type} [CommRing R]

/-- Two ideals with the same base changes to zero are equal.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the lemma `F77B.ideal_eq_of_forall_map_eq_bot_iff`
of the solution of `AlgebraicGeometry.PolarisedAbelianScheme.exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two`
(checked against source); Mathlib `Ideal.map_quotient_self`, `Ideal.mk_ker` (checked against Mathlib source). -/
theorem ideal_eq_of_forall_map_eq_bot_iff {S : Type} [CommRing S] (J₁ J₂ : Ideal S)
    (h : ∀ (B : Type) [CommRing B] (ψ : S →+* B), J₁.map ψ = ⊥ ↔ J₂.map ψ = ⊥) : J₁ = J₂ := by
  have key : ∀ J J' : Ideal S, (∀ (B : Type) [CommRing B] (ψ : S →+* B), J.map ψ = ⊥ → J'.map ψ = ⊥) →
      J' ≤ J := by
    intro J J' hJ
    have h1 := hJ (S ⧸ J) (Ideal.Quotient.mk J) (Ideal.map_quotient_self J)
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h1
    exact h1
  exact le_antisymm (key J₂ J₁ fun B _ ψ => (h B ψ).2) (key J₁ J₂ fun B _ ψ => (h B ψ).1)

/-- A condition on realizations cut out on every affine point of `E` by a finitely generated ideal, compatibly with
the realizations over that point, gives a natural family of finitely generated ideals (the input of FLT's gluing
lemma) whose vanishing at a classifying map is the condition.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the naturality step (`ideal_eq_of_forall_map_eq_bot_iff`
with the realizations from `cl_surjective`) of the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two`
(checked against source). -/
theorem exists_ideal_natural_of_chart (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0})
    (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ (-1) (-1)) X.L E πE cl)
    (P : ∀ (B : Type) [CommRing B] (φ : R →+* B) {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of B)}
      (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
      WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L' → Prop)
    (hP : ∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), ∃ I : Ideal R₀, I.FG ∧
      ∀ (B : Type) [CommRing B] (ψ : R₀ →+* B) (φ : R →+* B) {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of B)} (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L'),
        (cl B φ L' g' hg i').1 = Spec.map (CommRingCat.ofHom ψ) ≫ s →
        (I.map ψ = ⊥ ↔ P B φ L' g' hg i')) :
    ∃ I : ∀ (R₀ : Type) [CommRing R₀], (Spec (CommRingCat.of R₀) ⟶ E) → Ideal R₀,
      (∀ (R₀ R₁ : Type) [CommRing R₀] [CommRing R₁] (ψ : R₀ →+* R₁) (s : Spec (CommRingCat.of R₀) ⟶ E),
        I R₁ (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (I R₀ s).map ψ) ∧
      (∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), (I R₀ s).FG) ∧
      (∀ (B : Type) [CommRing B] (φ : R →+* B) {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of B)}
        (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L'),
        I B (cl B φ L' g' hg i').1 = ⊥ ↔ P B φ L' g' hg i') := by
  choose I hI using hP
  refine ⟨I, ?_, fun R₀ _ s => (hI R₀ s).1, ?_⟩
  · intro R₀ R₁ _ _ ψ s
    refine ideal_eq_of_forall_map_eq_bot_iff _ _ fun B _ ψ' => ?_
    obtain ⟨ρ, i', hcl⟩ := exists_weilAction_cl_eq X E πE cl hE
      (Spec.map (CommRingCat.ofHom ψ') ≫ Spec.map (CommRingCat.ofHom ψ) ≫ s)
    have hcl' : (cl B ρ _ _ (isGroupPullback_baseChange X ρ) i').1 =
        Spec.map (CommRingCat.ofHom (ψ'.comp ψ)) ≫ s :=
      hcl.trans (by rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc])
    rw [Ideal.map_map, (hI R₁ _).2 B ψ' ρ _ _ (isGroupPullback_baseChange X ρ) i' hcl,
      (hI R₀ s).2 B (ψ'.comp ψ) ρ _ _ (isGroupPullback_baseChange X ρ) i' hcl']
  · intro B _ φ A' f' L' g' hg i'
    have h := (hI B (cl B φ L' g' hg i').1).2 B (RingHom.id B) φ L' g' hg i'
      (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])
    rwa [Ideal.map_id] at h

/-- (A2) assembled: Rosati compatibility and symmetry cut a closed subscheme of `E`, locally of finite presentation,
from the chart ideal inputs `hros` and `hsym` (on each affine point of `E` each condition is the vanishing of a
finitely generated ideal, compatibly with the realizations over that point), glued by FLT's
`Scheme.exists_isClosedImmersion_locallyOfFinitePresentation_forall_exists_comp_eq_iff_ideal_eq_bot`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the gluing step of `F77B.mainF77` in the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two`
(checked against source), with Rosati compatibility and symmetry in place of the canonical polarisation data. -/
theorem exists_isClosedImmersion_iff_rosatiCompatible_and_isSymmetric_of_steps
    (star : QuadraticAlgebra ℤ (-1) (-1) → QuadraticAlgebra ℤ (-1) (-1))
    (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ (-1) (-1)) X.L E πE cl)
    (hros : ∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), ∃ I : Ideal R₀, I.FG ∧
      ∀ (B : Type) [CommRing B] (ψ : R₀ →+* B) (φ : R →+* B) {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of B)} (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L'),
        (cl B φ L' g' hg i').1 = Spec.map (CommRingCat.ofHom ψ) ≫ s →
        (I.map ψ = ⊥ ↔ Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act
          i'.act_over star))
    (hsym : ∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), ∃ I : Ideal R₀, I.FG ∧
      ∀ (B : Type) [CommRing B] (ψ : R₀ →+* B) (φ : R →+* B) {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of B)} (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L'),
        (cl B φ L' g' hg i').1 = Spec.map (CommRingCat.ofHom ψ) ≫ s →
        (I.map ψ = ⊥ ↔ Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol))) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ E), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z, y ≫ ι = (cl R' φ L' g' hg i').1) ↔
          (Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol))) := by
  obtain ⟨I₁, hI₁n, hI₁fg, hI₁⟩ := exists_ideal_natural_of_chart X E πE cl hE
    (fun B _ φ A' f' L' g' _ i' =>
      Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star) hros
  obtain ⟨I₂, hI₂n, hI₂fg, hI₂⟩ := exists_ideal_natural_of_chart X E πE cl hE
    (fun B _ φ A' f' L' g' _ _ => Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol)) hsym
  obtain ⟨Z, ι, hι, hlfp, hZ⟩ :=
    Scheme.exists_isClosedImmersion_locallyOfFinitePresentation_forall_exists_comp_eq_iff_ideal_eq_bot E
      (fun R₀ _ s => I₁ R₀ s ⊔ I₂ R₀ s)
      (fun R₀ R₁ _ _ ψ s => by simp only [hI₁n, hI₂n, Ideal.map_sup])
      (fun R₀ _ s => Submodule.FG.sup (hI₁fg R₀ s) (hI₂fg R₀ s))
  refine ⟨Z, ι, hι, hlfp, fun R' _ φ A' f' L' g' hg i' => ?_⟩
  exact (hZ R' _).trans (sup_eq_bot_iff.trans (and_congr (hI₁ R' φ L' g' hg i') (hI₂ R' φ L' g' hg i')))

end PolLocus

/-! ### The symmetry chart ideal -/

section SymLocus

variable {g d n : ℕ} {R : Type} [CommRing R]

/-- A closed immersion into an affine scheme, locally of finite presentation, is cut out by a finitely generated
ideal: a map `Spec B → Spec S` factors through it exactly when the ideal maps to zero in `B`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the lemma `exists_ideal_fg_of_isClosedImmersion`
of the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two`
(`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two.lean`
l.56, Apache License 2.0; copied, universe fixed to `0`); Mathlib `IsClosedImmersion.Spec_iff`,
`Algebra.FinitePresentation.ker_fG_of_surjective` (checked against Mathlib source). -/
theorem exists_ideal_fg_of_isClosedImmersion {S : Type} [CommRing S] {Z : Scheme.{0}}
    (j : Z ⟶ Spec (CommRingCat.of S)) [hj : IsClosedImmersion j] [hlfp : LocallyOfFinitePresentation j] :
    ∃ I : Ideal S, I.FG ∧ ∀ (B : Type) [CommRing B] (φ : S →+* B),
      (∃ ψ' : Spec (CommRingCat.of B) ⟶ Z, ψ' ≫ j = Spec.map (CommRingCat.ofHom φ)) ↔ I.map φ = ⊥ := by
  obtain ⟨I, e, he⟩ := (IsClosedImmersion.Spec_iff (f := j)).mp hj
  refine ⟨I, ?_, fun B _ φ => ⟨?_, ?_⟩⟩
  · have h1 : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
      have : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = e.inv ≫ j := by
        rw [he, e.inv_hom_id_assoc]
      rw [this]
      infer_instance
    rw [LocallyOfFinitePresentation.SpecMap_iff, CommRingCat.hom_ofHom] at h1
    have h2 : Algebra.FinitePresentation S (S ⧸ I) := by
      rw [← RingHom.finitePresentation_algebraMap]
      exact h1
    have h3 := Algebra.FinitePresentation.ker_fG_of_surjective (Ideal.Quotient.mkₐ S I)
      (Ideal.Quotient.mkₐ_surjective S I)
    have hk : RingHom.ker (Ideal.Quotient.mkₐ S I).toRingHom = I := Ideal.mk_ker
    rwa [hk] at h3
  · rintro ⟨ψ', hψ'⟩
    obtain ⟨χ, hχ⟩ := Spec.map_surjective (ψ' ≫ e.hom)
    have h1 : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ χ) = Spec.map (CommRingCat.ofHom φ) := by
      rw [Spec.map_comp, hχ, Category.assoc, ← hψ', he]
    have h2 := Spec.map_injective h1
    rw [Ideal.map_eq_bot_iff_le_ker]
    intro x hx
    have h3 := congrArg (fun ξ => (CommRingCat.Hom.hom ξ) x) h2
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h3
    rw [RingHom.mem_ker, ← h3, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  · intro hI
    rw [Ideal.map_eq_bot_iff_le_ker] at hI
    refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I φ fun x hx => RingHom.mem_ker.mp (hI hx))) ≫
      e.inv, ?_⟩
    rw [he, Category.assoc, e.inv_hom_id_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      Ideal.Quotient.lift_comp_mk]

/-- Inverses of the group law depend only on the underlying morphisms.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the lemma `SYMBC.inv_coe_congr` of the solution of
`AlgebraicGeometry.Polarisation.IsSymmetric.pullback_of_isPullback`
(`P2M/Sol/S_AlgebraicGeometry_Polarisation_IsSymmetric_pullback_of_isPullback.lean`, Apache License 2.0; copied,
universe fixed to `0`). -/
theorem inv_coe_congr {S : Type} [CommRing S] {A T : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (ht : t₁ = t₂)
    {P₁ : SchemeHomOver t₁ f} {P₂ : SchemeHomOver t₂ f} (hP : P₁.1 = P₂.1) :
    (L.inv t₁ P₁).1 = (L.inv t₂ P₂).1 := by
  subst ht
  rw [Subtype.ext hP]

/-- Inverses of the group law commute with precomposition.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the lemma `SYMBC.inv_natural` of the solution of
`AlgebraicGeometry.Polarisation.IsSymmetric.pullback_of_isPullback` (Apache License 2.0; copied, universe fixed to
`0`). -/
theorem inv_natural {S : Type} [CommRing S] {A T T' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (t : T ⟶ Spec (CommRingCat.of S)) (t' : T' ⟶ Spec (CommRingCat.of S))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) =
      L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  let _inst : Group (SchemeHomOver t f) := L.pointGroup t
  let _inst' : Group (SchemeHomOver t' f) := L.pointGroup t'
  let F : SchemeHomOver t f →* SchemeHomOver t' f :=
    MonoidHom.mk' (GoodReductionJacobian.schemeHomOverComp ψ hψ) (fun a b => L.mul_natural t t' ψ hψ a b)
  exact map_inv F x

/-- A group pullback commutes with negation.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the steps `hinv` and `hneg` of the solution of
`AlgebraicGeometry.Polarisation.IsSymmetric.pullback_of_isPullback` (Apache License 2.0; copied, with the
multiplicativity hypothesis read off `IsGroupPullback`). -/
theorem negMor_comp_of_isGroupPullback {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')} {g : A' ⟶ A}
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f') (hg : IsGroupPullback φ L L' g) :
    Polarisation.negMor f' L' ≫ g = g ≫ Polarisation.negMor f L := by
  obtain ⟨hpb, hmul⟩ := hg
  have hinv : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (P : SchemeHomOver t' f'),
      (L'.inv t' P).1 ≫ g =
        (L.inv (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ g, by rw [Category.assoc, hpb.w, ← Category.assoc, P.2]⟩).1 := by
    intro T t' P
    let _inst : Group (SchemeHomOver t' f') := L'.pointGroup t'
    let _inst' : Group (SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f) :=
      L.pointGroup (t' ≫ Spec.map (CommRingCat.ofHom φ))
    let F : SchemeHomOver t' f' →* SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom φ)) f :=
      MonoidHom.mk' (fun P => ⟨P.1 ≫ g, by rw [Category.assoc, hpb.w, ← Category.assoc, P.2]⟩)
        (fun a b => Subtype.ext (hmul t' a b))
    exact congrArg Subtype.val (map_inv F P)
  have lhs := hinv f' (Polarisation.idPt f')
  have rhs := congrArg Subtype.val (inv_natural L f (g ≫ f) g rfl (Polarisation.idPt f))
  simp only [GoodReductionJacobian.schemeHomOverComp_coe] at rhs
  change (L'.inv f' (Polarisation.idPt f')).1 ≫ g = g ≫ (L.inv f (Polarisation.idPt f)).1
  rw [lhs, rhs]
  apply inv_coe_congr L hpb.w.symm
  simp only [Polarisation.idPt, GoodReductionJacobian.schemeHomOverComp_coe, Category.id_comp, Category.comp_id]

/-- Along a group pullback `g`, symmetry of `g^* 𝓛` is local isomorphy of `g^* (neg^* 𝓛)` and `g^* 𝓛`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the isomorphism `e` of the solution of
`AlgebraicGeometry.Polarisation.IsSymmetric.pullback_of_isPullback` (Apache License 2.0; copied, both directions);
Mathlib `Scheme.Modules.pullbackComp`, `Scheme.Modules.pullbackCongr`. -/
theorem isSymmetric_iff_locIsoOnBase_of_isGroupPullback {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')} {g : A' ⟶ A}
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f') (hg : IsGroupPullback φ L L' g) (𝓛 : A.Modules) :
    Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g).obj 𝓛) ↔
      Polarisation.LocIsoOnBase f'
        ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback (Polarisation.negMor f L)).obj 𝓛))
        ((Scheme.Modules.pullback g).obj 𝓛) := by
  have hneg := negMor_comp_of_isGroupPullback φ L L' hg
  let e : (Scheme.Modules.pullback (Polarisation.negMor f' L')).obj ((Scheme.Modules.pullback g).obj 𝓛) ≅
      (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback (Polarisation.negMor f L)).obj 𝓛) :=
    (Scheme.Modules.pullbackComp (Polarisation.negMor f' L') g).app 𝓛 ≪≫
      (Scheme.Modules.pullbackCongr hneg).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp g (Polarisation.negMor f L)).app 𝓛).symm
  constructor
  · intro h s
    obtain ⟨U, hs, ⟨e'⟩⟩ := h s
    exact ⟨U, hs, ⟨(Scheme.Modules.pullback _).mapIso e.symm ≪≫ e'⟩⟩
  · intro h s
    obtain ⟨U, hs, ⟨e'⟩⟩ := h s
    exact ⟨U, hs, ⟨(Scheme.Modules.pullback _).mapIso e ≪≫ e'⟩⟩

/-- (A2.sym) built: on each affine point `s` of `E`, symmetry of the pulled back polarisation is the vanishing of a
finitely generated ideal, compatibly with the realizations over `s`. The ideal is the pullback, along the
structure map of `s`, of the ideal of FLT's closed subscheme of `Spec R` where `neg^* pol` and `pol` agree locally on
the base.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback`
(`Theorems/Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback.lean`
l.20, ported) for `neg^* pol` and `pol`, with the solution of
`AlgebraicGeometry.Polarisation.IsSymmetric.pullback_of_isPullback` for the negation compatibility; combined as
`F77B.exists_ideal_pol` combines its inputs (checked against source). -/
theorem exists_ideal_fg_map_eq_bot_iff_isSymmetric (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0})
    (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE) :
    ∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), ∃ I : Ideal R₀, I.FG ∧
      ∀ (B : Type) [CommRing B] (ψ : R₀ →+* B) (φ : R →+* B) {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of B)} (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L'),
        (cl B φ L' g' hg i').1 = Spec.map (CommRingCat.ofHom ψ) ≫ s →
        (I.map ψ = ⊥ ↔ Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol)) := by
  obtain ⟨Z, ι, hι, hlfp, hZ⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback
      X.L X.bundle ((Scheme.Modules.pullback (Polarisation.negMor X.f X.L)).obj X.pol) X.pol
      (Scheme.Modules.IsInvertible.pullback _ X.pol_isInvertible) X.pol_isInvertible
  obtain ⟨J, hJfg, hJ⟩ := exists_ideal_fg_of_isClosedImmersion (hj := hι) (hlfp := hlfp) ι
  intro R₀ _ s
  refine ⟨J.map (Spec.preimage (s ≫ πE)).hom, hJfg.map _, ?_⟩
  intro B _ ψ φ A' f' L' g' hg i' hcl
  have h1 : Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (ψ.comp (Spec.preimage (s ≫ πE)).hom)) := by
    rw [← (cl B φ L' g' hg i').2, hcl, Category.assoc, CommRingCat.ofHom_comp, Spec.map_comp,
      CommRingCat.ofHom_hom, Spec.map_preimage]
  have hφ : φ = ψ.comp (Spec.preimage (s ≫ πE)).hom := congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  have hg' := hg
  obtain ⟨hpb, -⟩ := hg'
  rw [Ideal.map_map, ← hφ]
  exact (hJ B φ).symm.trans ((hZ B φ g' hpb).trans
    (isSymmetric_iff_locIsoOnBase_of_isGroupPullback φ X.L L' hg X.pol).symm)

end SymLocus

end HodgeLean.Foundations.Library.Families.WeilModuliU2LSteps

end
