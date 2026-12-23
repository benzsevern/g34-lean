/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Theorems/Thm_CerednikDrinfeld_QM_trace_eq_of_smooth_of_isCommutative_of_forall_injective_trace_eq.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_CerednikDrinfeld_QM_exists_injective_range_iff_isTangentVector.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU2LRosatiSteps
public import HodgeLean.Foundations.Library.Families.WeilModuliU2LTangentSteps
public import HodgeLean.Foundations.Library.Families.WeilModuliU2LocusSteps
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot

@[expose] public section

/-! # The closed Weil locus for an order of an imaginary quadratic field, built from two geometric inputs

U2's closed Weil locus (`WeilModuliU2LocusSteps`, `WeilModuliU2LSteps`,
`WeilModuliU2LChartSteps`, `WeilModuliU2LRosatiSteps`, built at `ℤ[ω]`) does not use the order beyond two
places, so each step is stated here once for a general order:

- for any commutative ring `O` (the order acts through `WeilAction O`): the chart trace of `act x₀`
  (`exists_chart_trace_eq`), the Rosati ideal at one element (`exists_ideal_fg_map_eq_bot_iff_rosatiCondAt`) and
  its finite sum (`exists_ideal_fg_map_eq_bot_iff_rosatiCompatible_of_finset`), the symmetry ideal
  (`exists_ideal_fg_map_eq_bot_iff_isSymmetric`), the gluing of the two ideals
  (`exists_isClosedImmersion_iff_rosatiCompatible_and_isSymmetric_of_steps`) and the case split on `star`
  (`exists_isClosedImmersion_of_loci`, for any `conj : O → O`);
- for `O = QuadraticAlgebra ℤ a b` (`ω² = a + b ω`, discriminant `D = b² + 4a`): the trace algebra. On a tangent
  space of dimension `2 sig` with `Φ² = a + b Φ` and `D ≠ 0`, `tr Φ - sig b = δ (p - sig)` with `δ² = D` and
  `p ≤ 2 sig`, so with the primes `≤ sig` invertible the trace condition for the conjugation holds exactly where
  `(tr Φ_ω - sig b)²` vanishes and fails exactly where `∏_{1 ≤ i ≤ sig} ((tr Φ_ω - sig b)² - D i²)` vanishes
  (`trace_dichotomy_of_mul_eq_add`). At `ℤ[ω]` (`D = -3`) this is main's `trace_omega_dichotomy`; at `ℤ[√-3]`
  (`D = -12`) the hypothesis `D` invertible is `2` and `3` invertible.

`exists_isClosedImmersion_iff_weilConditions_of_steps` assembles the closed Weil locus at `QuadraticAlgebra ℤ a b`
from the two geometric inputs that are not one step, taken as hypotheses: positivity of the Rosati involution
(`hpos`) and a finite Rosati test (`hfin`). Main's `ℤ[ω]` lemmas keep their statements; each is the case
`O = ℤ[ω]` of the statement here.

The proofs are main's, which copy FLT's solutions (anthropics/fermats-last-theorem at 6e837e75,
Apache License 2.0), with the order made a variable. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliQuadraticLocusSteps

/-! ### Linear algebra of `Φ² = a + b Φ` -/

/-- An endomorphism with `Φ² = a + b Φ` on a finite-dimensional space, with a root `r` of `X² - b X - a` and
`δ = 2r - b ≠ 0`: `Φ = δ P + (b - r)` for the idempotent `P = (Φ - (b - r)) / δ`, so
`tr Φ = δ p + (b - r) dim V` with `p = rank P ≤ dim V`. Source: Birkenhake–Lange, Complex Abelian Varieties,
2nd ed. (2004), §9.6 (the type `(r, s)` of an action of an imaginary quadratic field on the tangent space;
citation not checked against the text); Mathlib `LinearMap.IsProj.trace` (checked against Mathlib source);
main's `WeilModuliU2LSteps.trace_eq_of_mul_add_add_one` is the case `a = b = -1`. -/
theorem trace_eq_of_mul_eq_add {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (a b : k) (Φ : V →ₗ[k] V) (hΦ : ∀ v, Φ (Φ v) = a • v + b • Φ v) (r : k) (hr : r * r = a + b * r)
    (hδ : 2 * r - b ≠ 0) :
    ∃ p : ℕ, p ≤ Module.finrank k V ∧
      LinearMap.trace k V Φ = (2 * r - b) * (p : k) + (b - r) * (Module.finrank k V : k) := by
  set c : k := (2 * r - b)⁻¹ with hcdef
  have hc : c * (2 * r - b) = 1 := inv_mul_cancel₀ hδ
  obtain ⟨P, hPv⟩ : ∃ P : V →ₗ[k] V, ∀ v, P v = c • (Φ v - (b - r) • v) :=
    ⟨c • (Φ - (b - r) • LinearMap.id), fun v => rfl⟩
  have hP : IsIdempotentElem P := by
    refine LinearMap.ext fun v => ?_
    show P (P v) = P v
    simp only [hPv, map_smul, map_sub, hΦ]
    match_scalars <;>
      first
        | linear_combination c * hc
        | linear_combination (-c) * hc
        | linear_combination (-c * (b - r)) * hc + (-c ^ 2) * hr
  have hdec : Φ = (2 * r - b) • P + (b - r) • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hPv, LinearMap.id_apply]
    match_scalars <;>
      first
        | linear_combination -hc
        | linear_combination hc
        | linear_combination (b - r) * hc
  have hproj := (LinearMap.isProj_range_iff_isIdempotentElem P).mpr hP
  refine ⟨Module.finrank k (LinearMap.range P), Submodule.finrank_le _, ?_⟩
  conv_lhs => rw [hdec]
  rw [map_add, map_smul, map_smul, hproj.trace, LinearMap.trace_id, smul_eq_mul, smul_eq_mul]

/-- With `dim V = 2 sig`: `tr Φ - sig b = (2r - b)(p - sig)` for some `p ≤ 2 sig`. Source:
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §9.6 (citation not checked against the text);
the computation of `trace_eq_of_mul_eq_add`. -/
theorem trace_sub_eq_mul_of_mul_eq_add {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (a b : k) (sig : ℕ) (hV : Module.finrank k V = 2 * sig)
    (Φ : V →ₗ[k] V) (hΦ : ∀ v, Φ (Φ v) = a • v + b • Φ v) (r : k) (hr : r * r = a + b * r)
    (hδ : 2 * r - b ≠ 0) :
    ∃ p : ℕ, p ≤ 2 * sig ∧ LinearMap.trace k V Φ - (sig : k) * b = (2 * r - b) * ((p : k) - sig) := by
  obtain ⟨p, hp, htr⟩ := trace_eq_of_mul_eq_add a b Φ hΦ r hr hδ
  refine ⟨p, hV ▸ hp, ?_⟩
  rw [htr, hV]
  push_cast
  ring

/-- The dichotomy of the type: for `x = δ (p - sig)` with `p ≤ 2 sig`, `δ² = D`, `D ≠ 0` and the primes `≤ sig`
nonzero, `x ≠ 0` exactly when `∏_{1 ≤ i ≤ sig} (x² - D i²) = 0` (`x² = D (p - sig)²`). `3` alone is not enough:
the trace condition is `p ≡ sig` modulo the residue characteristic, and `|p - sig| ≤ sig`; main's
`WeilModuliU2LSteps.ne_zero_iff_prod_eq_zero` is the case `D = -3`. -/
theorem ne_zero_iff_prod_eq_zero_of_sq {k : Type} [Field k] (sig : ℕ) (δ D : k) (hsq : δ ^ 2 = D) (hD : D ≠ 0)
    (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → (p : k) ≠ 0) (p : ℕ) (hp : p ≤ 2 * sig) (x : k)
    (hx : x = δ * ((p : k) - sig)) :
    x ≠ 0 ↔ ∏ i ∈ Finset.Icc 1 sig, (x ^ 2 - D * (i : k) ^ 2) = 0 := by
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
    have hi' := WeilModuliU2LSteps.natCast_ne_zero_of_le sig hsig (by omega) hi.2
    have hDi : D * (i : k) ^ 2 = 0 := by linear_combination -hzero
    rcases mul_eq_zero.1 hDi with h | h
    · exact hD h
    · exact hi' ((pow_eq_zero_iff two_ne_zero).1 h)

/-- The trace condition of signature `(sig, sig)` for the generator over an algebraically closed field, as two
vanishing conditions: with `dim V = 2 sig`, `Φ² = a + b Φ`, `D = b² + 4a ≠ 0` and the primes `≤ sig` nonzero,
`tr Φ = sig b` exactly when `(tr Φ - sig b)² = 0`, and `tr Φ ≠ sig b` exactly when
`∏_{1 ≤ i ≤ sig} ((tr Φ - sig b)² - D i²) = 0`. Source: the lemmas `trace_sub_eq_mul_of_mul_eq_add` and
`ne_zero_iff_prod_eq_zero_of_sq`; main's `WeilModuliU2LSteps.trace_omega_dichotomy` is the case `a = b = -1`.
-/
theorem trace_dichotomy_of_mul_eq_add {k V : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (a b : k) (sig : ℕ) (hD : b ^ 2 + 4 * a ≠ 0)
    (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → (p : k) ≠ 0)
    (hV : Module.finrank k V = 2 * sig) (Φ : V →ₗ[k] V) (hΦ : ∀ v, Φ (Φ v) = a • v + b • Φ v) :
    (LinearMap.trace k V Φ = (sig : k) * b ↔ (LinearMap.trace k V Φ - (sig : k) * b) ^ 2 = 0) ∧
      (LinearMap.trace k V Φ ≠ (sig : k) * b ↔
        ∏ i ∈ Finset.Icc 1 sig,
          ((LinearMap.trace k V Φ - (sig : k) * b) ^ 2 - (b ^ 2 + 4 * a) * (i : k) ^ 2) = 0) := by
  obtain ⟨r, hrroot⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : k) * Polynomial.X ^ 2 + Polynomial.C (-b) * Polynomial.X + Polynomial.C (-a))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; exact two_ne_zero)
  have hr : r * r = a + b * r := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_mul] at hrroot
    linear_combination hrroot
  have hsq : (2 * r - b) ^ 2 = b ^ 2 + 4 * a := by linear_combination 4 * hr
  have hδ : 2 * r - b ≠ 0 := by
    intro h
    apply hD
    rw [← hsq, h, zero_pow two_ne_zero]
  obtain ⟨p, hp, hx⟩ := trace_sub_eq_mul_of_mul_eq_add a b sig hV Φ hΦ r hr hδ
  have hne := ne_zero_iff_prod_eq_zero_of_sq sig _ _ hsq hD hsig p hp _ hx
  refine ⟨?_, ?_⟩
  · rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  · rw [← hne, Ne, Ne, sub_eq_zero]

/-! ### The trace condition through the generator -/

section TraceGenerator

variable {R' : Type} [CommRing R'] {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
  {L' : RelativeGroupLaw R' f'}

/-- The trace condition of signature `(sig, sig)` for an action of an order `O` with involution `star` at one
geometric point `sk` (the inner clause of the U2 statements; main's `WeilModuliU2LSteps.TraceCondAt` is the case
`O = ℤ[ω]`). Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), def:weiltype l.139-141 (checked against source);
`WeilModuli.WeilStructure.act_trace`. -/
def TraceCondAt {O : Type} [CommRing O] (star : O → O) (sig : ℕ) (i' : WeilAction O f' L') (k : Type) [Field k]
    (sk : R' →+* k) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
    (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
    (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
    (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
    (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
    ∀ (x : O) (Φ : V →ₗ[k] V),
      (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
    ∀ m : ℤ, x + star x = (m : O) →
      LinearMap.trace k V Φ = ((sig * m : ℤ) : k)

/-- The tangent map of the generator `ω` of `QuadraticAlgebra ℤ a b` satisfies `Φ² = a + b Φ`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), def:weiltype l.139-141 (`K` acts on the tangent
space; checked against source); Mathlib `QuadraticAlgebra.omega_mul_omega_eq_add` (checked against
Mathlib source); main's `WeilModuliU2LSteps.tangent_omega_mul_add_add_one` is the case `a = b = -1`. -/
theorem tangent_omega_mul_eq_add {a b : ℤ} (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L')
    {k : Type} [Field k] {sk : R' →+* k} {V : Type} [AddCommGroup V] [Module k V]
    {τ : V → SchemeHomOver (tangentBase k sk) f'} (hinj : Function.Injective τ)
    (hadd : ∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w))
    (hex : ∀ x : QuadraticAlgebra ℤ a b,
      ∃ Φ : V →ₗ[k] V, ∀ v, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v))
    (Φω : V →ₗ[k] V)
    (hΦω : ∀ v, τ (Φω v) = pushPt (i'.act QuadraticAlgebra.omega) (i'.act_over QuadraticAlgebra.omega) (τ v)) :
    ∀ v, Φω (Φω v) = (a : k) • v + (b : k) • Φω v := by
  choose Ψf hΨf using hex
  have hΨadd : ∀ x y, Ψf (x + y) = Ψf x + Ψf y := fun x y => LinearMap.ext fun v => hinj (by
    rw [LinearMap.add_apply, hadd, hΨf, hΨf, hΨf]
    exact i'.act_add x y (tangentBase k sk) (τ v))
  have hΨ1 : Ψf 1 = LinearMap.id := LinearMap.ext fun v => hinj (by
    rw [hΨf, LinearMap.id_apply]
    exact (WeilModuliU2LSteps.pushPt_congr _ _ _ (Category.id_comp _) i'.act_one _).trans
      (WeilModuliU2LSteps.pushPt_id _ _))
  have hΨω : Ψf QuadraticAlgebra.omega = Φω := WeilModuliU2LSteps.linearMap_eq_of_pushPt hinj (hΨf _) hΦω
  intro v
  let Ψv : QuadraticAlgebra ℤ a b →+ V := AddMonoidHom.mk' (fun x => Ψf x v) (fun x y => by
    show Ψf (x + y) v = Ψf x v + Ψf y v
    rw [hΨadd, LinearMap.add_apply])
  have hΨv : ∀ x, Ψv x = Ψf x v := fun x => rfl
  have h1 : Ψv (a • 1 + b • QuadraticAlgebra.omega) = a • Ψv 1 + b • Ψv QuadraticAlgebra.omega := by
    rw [map_add, map_zsmul, map_zsmul]
  rw [← QuadraticAlgebra.omega_mul_omega_eq_add, hΨv, hΨv, hΨv, hΨ1, hΨω, LinearMap.id_apply] at h1
  have hsq : Φω (Φω v) = Ψf (QuadraticAlgebra.omega * QuadraticAlgebra.omega) v := hinj (by
    rw [hΦω, hΦω, hΨf, WeilModuliU2LSteps.pushPt_pushPt]
    exact WeilModuliU2LSteps.pushPt_congr _ _ _ _ (i'.act_mul _ _).symm _)
  rw [hsq, h1, Int.cast_smul_eq_zsmul k a v, Int.cast_smul_eq_zsmul k b (Φω v)]

/-- At one geometric point and one tangent space of dimension `2 sig`, the trace condition for the conjugation of
`QuadraticAlgebra ℤ a b` (all `x`) is `tr Φ_ω = sig b`: `Φ_x = re x + im x · Φ_ω` and `x + x̄ = 2 re x + b im x`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), def:weiltype l.139-141 (both embeddings of `K`
with multiplicity `n`; checked against source); Mathlib `QuadraticAlgebra.re_smul_add_im_smul`,
`QuadraticAlgebra.re_star` (checked against Mathlib source); main's `WeilModuliU2LSteps.traceCond_iff_trace_omega`
is the case `a = b = -1`. -/
theorem traceCond_iff_trace_omega_eq {a b : ℤ} (sig : ℕ) (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L')
    {k : Type} [Field k] {sk : R' →+* k} {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {τ : V → SchemeHomOver (tangentBase k sk) f'} (hinj : Function.Injective τ)
    (hadd : ∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w))
    (hV : Module.finrank k V = 2 * sig)
    (hex : ∀ x : QuadraticAlgebra ℤ a b,
      ∃ Φ : V →ₗ[k] V, ∀ v, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v))
    (Φω : V →ₗ[k] V)
    (hΦω : ∀ v, τ (Φω v) = pushPt (i'.act QuadraticAlgebra.omega) (i'.act_over QuadraticAlgebra.omega) (τ v)) :
    (∀ (x : QuadraticAlgebra ℤ a b) (Φ : V →ₗ[k] V),
        (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
      ∀ m : ℤ, x + Star.star x = (m : QuadraticAlgebra ℤ a b) →
        LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ↔
      LinearMap.trace k V Φω = (sig : k) * (b : k) := by
  choose Ψf hΨf using hex
  have hΨadd : ∀ x y, Ψf (x + y) = Ψf x + Ψf y := fun x y => LinearMap.ext fun v => hinj (by
    rw [LinearMap.add_apply, hadd, hΨf, hΨf, hΨf]
    exact i'.act_add x y (tangentBase k sk) (τ v))
  let Ψ : QuadraticAlgebra ℤ a b →+ (V →ₗ[k] V) := AddMonoidHom.mk' Ψf hΨadd
  have hΨ1 : Ψf 1 = LinearMap.id := LinearMap.ext fun v => hinj (by
    rw [hΨf, LinearMap.id_apply]
    exact (WeilModuliU2LSteps.pushPt_congr _ _ _ (Category.id_comp _) i'.act_one _).trans
      (WeilModuliU2LSteps.pushPt_id _ _))
  have hΨω : Ψf QuadraticAlgebra.omega = Φω := WeilModuliU2LSteps.linearMap_eq_of_pushPt hinj (hΨf _) hΦω
  have htrace : ∀ x : QuadraticAlgebra ℤ a b, LinearMap.trace k V (Ψf x) =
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
    have hm : (QuadraticAlgebra.omega : QuadraticAlgebra ℤ a b) + Star.star QuadraticAlgebra.omega =
        ((b : ℤ) : QuadraticAlgebra ℤ a b) := by
      ext <;> simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
    rw [H QuadraticAlgebra.omega Φω hΦω b hm, Int.cast_mul, Int.cast_natCast]
  · intro H x Φ hΦ m hm
    have hΦx : Φ = Ψf x := WeilModuliU2LSteps.linearMap_eq_of_pushPt hinj hΦ (hΨf x)
    have hre := congrArg QuadraticAlgebra.re hm
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_star, QuadraticAlgebra.re_intCast, Int.cast_id] at hre
    rw [hΦx, htrace, H, ← hre]
    push_cast
    ring

end TraceGenerator

section Chart

variable {O : Type} [CommRing O] {g d n : ℕ} {R : Type} [CommRing R]

/-- The classifying map does not depend on the proof of the group pullback property.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B4Proof.cl_val_congr` (Apache License 2.0;
copied). -/
theorem cl_val_congr (X : PolarisedAbelianScheme g d n R) {E : Scheme.{0}} {πE : E ⟶ Spec (CommRingCat.of R)}
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (R' : Type) [CommRing R'] (r₁ r₂ : R →+* R') (e : r₁ = r₂)
    {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A)
    (hg₁ : IsGroupPullback r₁ X.L L' g') (hg₂ : IsGroupPullback r₂ X.L L' g')
    (X' : WeilAction O f' L') :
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
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl)
    {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (r : R →+* R₀) (ψ : R₀ →+* R₁)
    (Xr : WeilAction O (pullback.snd X.f (Spec.map (CommRingCat.ofHom r)))
      (X.L.baseChange (Spec.map (CommRingCat.ofHom r))))
    (Xr' : WeilAction O (pullback.snd X.f (Spec.map (CommRingCat.ofHom (ψ.comp r))))
      (X.L.baseChange (Spec.map (CommRingCat.ofHom (ψ.comp r)))))
    (h : (cl R₁ (ψ.comp r) _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X (ψ.comp r)) Xr').1 =
      Spec.map (CommRingCat.ofHom ψ) ≫ (cl R₀ r _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X r) Xr).1) :
    Xr' = WeilModuliU2LChartSteps.pullbackAction (WeilModuliU2LChartSteps.isGroupPullback_canMap X.L r (ψ.comp r) ψ rfl) Xr := by
  apply hE.cl_injective R₁ (ψ.comp r) _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X (ψ.comp r))
  apply Subtype.ext
  rw [h]
  exact (hE.cl_comp R₀ r _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X r) Xr R₁ ψ _ _
    (WeilModuliU2LSteps.isGroupPullback_baseChange X (ψ.comp r)) (WeilModuliU2LChartSteps.pullbackAction _ Xr)
    (WeilModuliU2LChartSteps.canMap X.f r (ψ.comp r) ψ rfl) (WeilModuliU2LChartSteps.isGroupPullback_canMap X.L _ _ _ _) (WeilModuliU2LChartSteps.canMap_fst _ _ _ _ _)
    (fun x => WeilModuliU2LChartSteps.pullbackAction_act_comp _ _ x)).symm

/-- Transport of `WeilModuliU2LChartSteps.EndTrace` of `act x` between actions on base changes related by their classifying maps.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B3Loc.actTrace_transport` (Apache License 2.0;
copied, for one element `x`). -/
theorem endTrace_transport (X : PolarisedAbelianScheme g d n R) {E : Scheme.{0}} {πE : E ⟶ Spec (CommRingCat.of R)}
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl)
    {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (r : R →+* R₀) (r' : R →+* R₁) (ψ : R₀ →+* R₁)
    (e : ψ.comp r = r')
    (Xr : WeilAction O (pullback.snd X.f (Spec.map (CommRingCat.ofHom r)))
      (X.L.baseChange (Spec.map (CommRingCat.ofHom r))))
    (Xr' : WeilAction O (pullback.snd X.f (Spec.map (CommRingCat.ofHom r')))
      (X.L.baseChange (Spec.map (CommRingCat.ofHom r'))))
    (h : (cl R₁ r' _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X r') Xr').1 =
      Spec.map (CommRingCat.ofHom ψ) ≫ (cl R₀ r _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X r) Xr).1)
    (x : O) (k : Type) [Field k] (sk : R₁ →+* k) (c : k) :
    WeilModuliU2LChartSteps.EndTrace (X.L.baseChange (Spec.map (CommRingCat.ofHom r'))) (Xr'.act x) (Xr'.act_over x) k sk c ↔
      WeilModuliU2LChartSteps.EndTrace (X.L.baseChange (Spec.map (CommRingCat.ofHom r))) (Xr.act x) (Xr.act_over x) k (sk.comp ψ) c := by
  subst e
  have hX := eq_pullbackAction_of_cl X cl hE r ψ Xr Xr' h
  subst hX
  exact WeilModuliU2LChartSteps.endTrace_iff_of_isGroupPullback (WeilModuliU2LChartSteps.isGroupPullback_canMap X.L r (ψ.comp r) ψ rfl) (Xr.act x) (Xr.act_over x)
    _ _ (WeilModuliU2LChartSteps.pullbackAction_act_comp _ Xr x) k sk c

/-- `WeilModuliU2LChartSteps.EndTrace` of `act x` for an action on a group pullback along `r` equals that of any action on the base change
along `r` with the same classifying map.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B3Loc.actTrace_iff_of_cl_eq` (Apache License 2.0;
copied, for one element `x`). -/
theorem endTrace_iff_of_cl_eq (X : PolarisedAbelianScheme g d n R) {E : Scheme.{0}}
    {πE : E ⟶ Spec (CommRingCat.of R)}
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl)
    {R' : Type} [CommRing R'] (r : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
    (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback r X.L L' g')
    (i' : WeilAction O f' L')
    (Xr : WeilAction O (pullback.snd X.f (Spec.map (CommRingCat.ofHom r)))
      (X.L.baseChange (Spec.map (CommRingCat.ofHom r))))
    (h : (cl R' r _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X r) Xr).1 = (cl R' r L' g' hg i').1)
    (x : O) (k : Type) [Field k] (sk : R' →+* k) (c : k) :
    WeilModuliU2LChartSteps.EndTrace L' (i'.act x) (i'.act_over x) k sk c ↔
      WeilModuliU2LChartSteps.EndTrace (X.L.baseChange (Spec.map (CommRingCat.ofHom r))) (Xr.act x) (Xr.act_over x) k sk c := by
  have hh := WeilModuliU2LChartSteps.isGroupPullback_isoPullback X.L hg
  have hgid : IsGroupPullback ((RingHom.id R').comp r) X.L L' g' := hg
  have hs' : WeilModuliU2LChartSteps.pullbackAction hh Xr = i' := by
    apply hE.cl_injective R' r L' g' hg
    apply Subtype.ext
    have k0 := hE.cl_comp R' r (X.L.baseChange (Spec.map (CommRingCat.ofHom r))) (pullback.fst _ _)
      (WeilModuliU2LSteps.isGroupPullback_baseChange X r) Xr R' (RingHom.id R') L' g' hgid (WeilModuliU2LChartSteps.pullbackAction hh Xr)
      (WeilModuliU2LChartSteps.isPullback_of_isGroupPullback hg).isoPullback.hom hh (IsPullback.isoPullback_hom_fst _)
      (fun x => WeilModuliU2LChartSteps.pullbackAction_act_comp _ _ x)
    rw [WeilModuliU2LChartSteps.Spec_map_ofHom_id, Category.id_comp, h] at k0
    rw [← k0]
    exact cl_val_congr X cl R' _ _ (RingHom.id_comp r).symm _ _ _ _ _
  subst hs'
  have T := WeilModuliU2LChartSteps.endTrace_iff_of_isGroupPullback hh (Xr.act x) (Xr.act_over x) ((WeilModuliU2LChartSteps.pullbackAction hh Xr).act x)
    ((WeilModuliU2LChartSteps.pullbackAction hh Xr).act_over x) (WeilModuliU2LChartSteps.pullbackAction_act_comp hh Xr x) k sk c
  rw [RingHom.comp_id] at T
  exact T

/-- (L) on one affine open chart `s : Spec Rc → E` through a point `e`: a basic open chart `Spec (Rc_c) → E` around
`e` and the trace function `t` of the tangent map of `act x₀` on it, for any order `O` and any `x₀ ∈ O`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `B3Loc.exists_chart`, `B3Loc.tcζ_cl_iff` and
`B3Loc.tcζ_chart_iff` of the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.exists_opens_isClosed_range_subset_iff_trace` (Apache License 2.0; adapted to
`WeilAction` of any order and the one element `x₀`); ported FLT Thm.
`CerednikDrinfeld.QM.exists_cover_forall_trace_eq_algebraMap_of_smooth_of_isCommutative`. -/
theorem exists_chart_trace_eq_of_chart (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0})
    (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl) (x₀ : O) (e : E)
    {Rc : Type} [CommRing Rc] (s : Spec (CommRingCat.of Rc) ⟶ E) (hs : IsOpenImmersion s) (𝔭 : PrimeSpectrum Rc)
    (h𝔭 : s.base 𝔭 = e) :
    ∃ (S : Type) (_ : CommRing S) (ι : Spec (CommRingCat.of S) ⟶ E) (_ : IsOpenImmersion ι) (t : S),
      e ∈ Set.range ι.base ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction O f' L') (k : Type) [Field k] (sk : R' →+* k) (σ : S →+* k),
        Spec.map (CommRingCat.ofHom σ) ≫ ι = Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1 →
        ∀ (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
          (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
          (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
          (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
          (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
          ∀ Φ : V →ₗ[k] V,
            (∀ v : V, τ (Φ v) =
              pushPt (i'.act x₀) (i'.act_over x₀) (τ v)) →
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
      (fun _ => i₀.act x₀) (fun _ => i₀.act_over x₀)
      (fun _ => i₀.act_hom x₀)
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
  have H0 : WeilModuliU2LChartSteps.EndTrace (X.L.baseChange (Spec.map (CommRingCat.ofHom ρ))) (i₀.act x₀)
      (i₀.act_over x₀) k (σ.comp (algebraMap Rc (Localization.Away (c i)))) (σ (t 0)) :=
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
  have T1 := endTrace_iff_of_cl_eq X cl hE φ L' g' hg i' Xφ (congrArg Subtype.val hXφ) x₀ k sk
    (σ (t 0))
  have T2 := endTrace_transport X cl hE φ (sk.comp φ) sk rfl Xφ Xk
    (by rw [hXk, hXφ]) x₀ k (RingHom.id k) (σ (t 0))
  have T3 := endTrace_transport X cl hE ρ (sk.comp φ) (σ.comp (algebraMap Rc (Localization.Away (c i)))) e₀ i₀ Xk
    (by rw [hXk, hi₀]; exact hcl') x₀ k (RingHom.id k) (σ (t 0))
  rw [RingHom.id_comp] at T2 T3
  exact (T1.2 (T2.1 (T3.2 H0))) V τ hinj hrange hadd hsmul Φ hΦ

/-- (L) built: every point of `E` has an affine open chart `Spec S → E` and `t ∈ S` such that, for every action whose
classifying map sends a point `sk` of its base into the chart through `σ`, the trace of the tangent map of `act x₀` on
the tangent space at `sk` is `σ t`; main's `WeilModuliU2LChartSteps.exists_chart_trace_omega_eq` is the case
`O = ℤ[ω]`, `x₀ = ω`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the chart step of the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.exists_opens_isClosed_range_subset_iff_trace` (Apache License 2.0; adapted
to `WeilAction`); Mathlib `AlgebraicGeometry.Scheme.exists_affine_mem_range_and_range_subset` (checked against
Mathlib source). -/
theorem exists_chart_trace_eq (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0})
    (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl) (x₀ : O) :
    ∀ e : E, ∃ (S : Type) (_ : CommRing S) (ι : Spec (CommRingCat.of S) ⟶ E) (_ : IsOpenImmersion ι) (t : S),
      e ∈ Set.range ι.base ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction O f' L') (k : Type) [Field k] (sk : R' →+* k) (σ : S →+* k),
        Spec.map (CommRingCat.ofHom σ) ≫ ι = Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1 →
        ∀ (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
          (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
          (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
          (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
          (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
          ∀ Φ : V →ₗ[k] V,
            (∀ v : V, τ (Φ v) =
              pushPt (i'.act x₀) (i'.act_over x₀) (τ v)) →
            LinearMap.trace k V Φ = σ t := by
  intro e
  obtain ⟨Rc, s, hs, ⟨𝔭, h𝔭⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (U := ⊤) (x := e) trivial
  exact exists_chart_trace_eq_of_chart X E πE cl hE x₀ e (Rc := Rc) s hs 𝔭 h𝔭

end Chart

/-! ### The trace locus -/

section TraceLocus

variable {a b : ℤ} {g d n : ℕ} {R : Type} [CommRing R]

/-- At a geometric point where the tangent trace of the generator `ω` of `QuadraticAlgebra ℤ a b` is `c` on every
tangent space, the trace condition holds exactly when `(c - sig b)² = 0` and fails exactly when
`∏_{1 ≤ i ≤ sig} ((c - sig b)² - D i²) = 0`, `D = b² + 4a` (main's
`WeilModuliU2LSteps.traceCondAt_iff_of_trace_omega_eq` is the case `a = b = -1`). Source: the lemmas
`traceCond_iff_trace_omega_eq`, `trace_dichotomy_of_mul_eq_add`, `WeilModuliU2LSteps.finrank_eq_of_isGroupPullback`. -/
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
    (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L') (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
    (hD : (b : k) ^ 2 + 4 * (a : k) ≠ 0) (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → (p : k) ≠ 0) (c : k)
    (hc : ∀ (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
      (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
      (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
      (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
      ∀ Φ : V →ₗ[k] V,
        (∀ v : V, τ (Φ v) = pushPt (i'.act QuadraticAlgebra.omega) (i'.act_over QuadraticAlgebra.omega) (τ v)) →
        LinearMap.trace k V Φ = c) :
    (TraceCondAt Star.star sig i' k sk ↔ (c - (sig : k) * (b : k)) ^ 2 = 0) ∧
      (¬ TraceCondAt Star.star sig i' k sk ↔ ∏ i ∈ Finset.Icc 1 sig, ((c - (sig : k) * (b : k)) ^ 2 - ((b : k) ^ 2 + 4 * (a : k)) * (i : k) ^ 2) = 0) := by
  -- on every tangent space the condition is `c = -sig`
  have key : ∀ (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
      (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
      (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
      (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
      Module.finrank k V = 2 * sig ∧
      ∃ Φω : V →ₗ[k] V,
        (∀ v, Φω (Φω v) = (a : k) • v + (b : k) • Φω v) ∧ LinearMap.trace k V Φω = c ∧
        ((∀ (x : QuadraticAlgebra ℤ a b) (Φ : V →ₗ[k] V),
          (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
          ∀ m : ℤ, x + Star.star x = (m : QuadraticAlgebra ℤ a b) →
            LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ↔ c = (sig : k) * (b : k)) := by
    intro V _ _ _ τ hinj hrange hadd hsmul
    have hV : Module.finrank k V = 2 * sig := by
      rw [WeilModuliU2LSteps.finrank_eq_of_isGroupPullback hT2 X φ L' g' hg k sk V τ hinj hrange hadd hsmul, hgsig]
    have hex : ∀ x : QuadraticAlgebra ℤ a b,
        ∃ Φ : V →ₗ[k] V, ∀ v, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v) := fun x =>
      (WeilModuliU2LSteps.existsUnique_linearMap_forall_eq_pushPt L' k sk V τ hinj hrange hadd hsmul (i'.act x) (i'.act_over x)
        (fun t P Q => i'.act_hom x t P Q)).exists
    obtain ⟨Φω, hΦω⟩ := hex QuadraticAlgebra.omega
    have htr : LinearMap.trace k V Φω = c := hc V τ hinj hrange hadd hsmul Φω hΦω
    refine ⟨hV, Φω, tangent_omega_mul_eq_add i' hinj hadd hex Φω hΦω, htr, ?_⟩
    rw [← htr]
    exact traceCond_iff_trace_omega_eq sig i' hinj hadd hV hex Φω hΦω
  obtain ⟨V₀, _, _, τ₀, hinj₀, hrange₀, hadd₀, hsmul₀⟩ := hT1 L' k sk
  have hV₀ : Module.finrank k V₀ = 2 * sig := by
    rw [WeilModuliU2LSteps.finrank_eq_of_isGroupPullback hT2 X φ L' g' hg k sk V₀ τ₀ hinj₀ hrange₀ hadd₀ hsmul₀, hgsig]
  have : Module.Finite k V₀ := Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, Φω, hΦ, htr, -⟩ := key V₀ τ₀ hinj₀ hrange₀ hadd₀ hsmul₀
  have hdich := trace_dichotomy_of_mul_eq_add (a : k) (b : k) sig hD hsig hV₀ Φω hΦ
  rw [htr] at hdich
  have hTC : TraceCondAt Star.star sig i' k sk ↔ c = (sig : k) * (b : k) := by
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
`V((t - sig b)²)` and its complement is `V(∏_{1 ≤ i ≤ sig} ((t - sig b)² - D i²))` (`traceCondAt_iff_of_trace_omega_eq`),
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
    (sig : ℕ) (hgsig : g = 2 * sig) (R : Type) [CommRing R] (hD : IsUnit ((b ^ 2 + 4 * a : ℤ) : R))
    (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → IsUnit ((p : ℕ) : R))
    (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ a b) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ a b) X.L E πE cl)
    (hL : ∀ e : E, ∃ (S : Type) (_ : CommRing S) (ι : Spec (CommRingCat.of S) ⟶ E) (_ : IsOpenImmersion ι) (t : S),
      e ∈ Set.range ι.base ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L') (k : Type) [Field k] (sk : R' →+* k) (σ : S →+* k),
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
        (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L'),
        (Set.range (cl R' φ L' g' hg i').1.base ⊆ (U : Set E) ↔
          (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : QuadraticAlgebra ℤ a b) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + Star.star x = (m : QuadraticAlgebra ℤ a b) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k))) := by
  rcases Nat.eq_zero_or_pos sig with hs0 | hs0
  · -- `sig = 0`: the tangent spaces are zero and the condition holds everywhere
    subst hs0
    refine ⟨⊤, by rw [TopologicalSpace.Opens.coe_top]; exact isClosed_univ, ?_⟩
    intro R' _ φ A' f' L' g' hg i'
    refine iff_of_true (by rw [TopologicalSpace.Opens.coe_top]; exact Set.subset_univ _) ?_
    intro k _ _ sk V _ _ _ τ hinj hrange hadd hsmul x Φ hΦ m hm
    have hV : Module.finrank k V = 0 := by
      rw [WeilModuliU2LSteps.finrank_eq_of_isGroupPullback hT2 X φ L' g' hg k sk V τ hinj hrange hadd hsmul, hgsig]
    have hz := finrank_zero_iff_forall_zero.mp hV
    rw [show Φ = 0 from LinearMap.ext fun v => hz _, map_zero]
    simp only [Nat.cast_zero, zero_mul, Int.cast_zero]
  have hDk : ∀ {R' : Type} [CommRing R'] (φ : R →+* R') {k : Type} [Field k] (sk : R' →+* k),
      (b : k) ^ 2 + 4 * (a : k) ≠ 0 := by
    intro R' _ φ k _ sk
    have h := (hD.map (sk.comp φ)).ne_zero
    rw [map_intCast] at h
    exact_mod_cast h
  have hsigk : ∀ {R' : Type} [CommRing R'] (φ : R →+* R') {k : Type} [Field k] (sk : R' →+* k) (p : ℕ),
      p.Prime → p ≤ sig → (p : k) ≠ 0 := by
    intro R' _ φ k _ sk p hp hle
    have h := ((hsig p hp hle).map (sk.comp φ)).ne_zero
    rwa [map_natCast] at h
  -- the locus: every geometric realization through the point satisfies the trace condition
  obtain ⟨W, hW⟩ : ∃ W : Set E, ∀ e, e ∈ W ↔ ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}}
      {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A)
      (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L')
      (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k),
      (∃ pt, (Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1).base pt = e) →
      TraceCondAt Star.star sig i' k sk :=
    ⟨{e | ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}}
      {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A)
      (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L')
      (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k),
      (∃ pt, (Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1).base pt = e) →
      TraceCondAt Star.star sig i' k sk}, fun e => Iff.rfl⟩
  -- on a chart, the condition at a realization through `ι 𝔮` is read off from `𝔮`
  have hloc : ∀ e : E, ∃ (S : Type) (_ : CommRing S) (ι : Spec (CommRingCat.of S) ⟶ E) (_ : IsOpenImmersion ι)
      (t : S), e ∈ Set.range ι.base ∧ ∀ (𝔮 : PrimeSpectrum S) (R' : Type) [CommRing R'] (φ : R →+* R')
        {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L')
        (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k),
        (∃ pt, (Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1).base pt = ι.base 𝔮) →
        (TraceCondAt Star.star sig i' k sk ↔ (t - (sig : S) * (b : S)) ^ 2 ∈ 𝔮.asIdeal) ∧
        (¬ TraceCondAt Star.star sig i' k sk ↔
          ∏ i ∈ Finset.Icc 1 sig, ((t - (sig : S) * (b : S)) ^ 2 - ((b : S) ^ 2 + 4 * (a : S)) * (i : S) ^ 2) ∈ 𝔮.asIdeal) := by
    intro e
    obtain ⟨S, _, ι, _, t, he, hS⟩ := hL e
    refine ⟨S, inferInstance, ι, inferInstance, t, he, ?_⟩
    intro 𝔮 R' _ φ A' f' L' g' hg i' k _ _ sk ⟨pt, hpt⟩
    obtain ⟨σ, hσ⟩ := WeilModuliU2LSteps.exists_ringHom_spec_comp_eq ι
      (Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1) pt ⟨𝔮, hpt.symm⟩
    have hmem := WeilModuliU2LSteps.mem_iff_of_spec_comp_eq ι σ _ hσ pt 𝔮 hpt
    have hK := traceCondAt_iff_of_trace_omega_eq hT1 hT2 sig hgsig hs0 X φ L' g' hg i' k sk (hDk φ sk)
      (hsigk φ sk) (σ t) (hS R' φ L' g' hg i' k sk σ hσ)
    rw [hmem, hmem]
    simp only [map_prod, map_sub, map_add, map_pow, map_mul, map_natCast, map_intCast, map_ofNat]
    exact hK
  -- membership in `W` and in its complement on a chart
  have hchart : ∀ e : E, ∃ (S : Type) (_ : CommRing S) (ι : Spec (CommRingCat.of S) ⟶ E) (_ : IsOpenImmersion ι)
      (t : S), e ∈ Set.range ι.base ∧ ∀ 𝔮 : PrimeSpectrum S,
        (ι.base 𝔮 ∈ W ↔ (t - (sig : S) * (b : S)) ^ 2 ∈ 𝔮.asIdeal) ∧
        (ι.base 𝔮 ∈ Wᶜ ↔ ∏ i ∈ Finset.Icc 1 sig, ((t - (sig : S) * (b : S)) ^ 2 - ((b : S) ^ 2 + 4 * (a : S)) * (i : S) ^ 2) ∈ 𝔮.asIdeal) := by
    intro e
    obtain ⟨S, _, ι, _, t, he, core⟩ := hloc e
    refine ⟨S, inferInstance, ι, inferInstance, t, he, fun 𝔮 => ?_⟩
    obtain ⟨k, _, _, ρ, i', hi'⟩ := WeilModuliU2LSteps.exists_weilAction_base_eq X E πE cl hE (ι.base 𝔮)
    have hc := core 𝔮 k ρ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X ρ) i' k (RingHom.id k) ⟨default, hi' default⟩
    refine ⟨⟨fun hin => hc.1.1 ((hW _).1 hin k ρ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X ρ) i' k (RingHom.id k)
      ⟨default, hi' default⟩), fun hm => (hW _).2 fun R'' _ φ'' A'' f'' L'' g'' hg'' i'' k' _ _ sk' hpt' =>
        ((core 𝔮 R'' φ'' L'' g'' hg'' i'' k' sk' hpt').1).2 hm⟩, ⟨fun hout => ?_, fun hprod hin => ?_⟩⟩
    · by_contra hprod
      refine hout ((hW _).2 fun R'' _ φ'' A'' f'' L'' g'' hg'' i'' k' _ _ sk' hpt' => ?_)
      by_contra hTC
      exact hprod (((core 𝔮 R'' φ'' L'' g'' hg'' i'' k' sk' hpt').2).1 hTC)
    · exact (hc.2.2 hprod) ((hW _).1 hin k ρ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X ρ) i' k (RingHom.id k)
        ⟨default, hi' default⟩)
  have hWcl : IsClosed W := isClosed_of_forall_exists_isOpenImmersion_forall_mem_iff_le W fun e => by
    obtain ⟨S, _, ι, _, t, he, h⟩ := hchart e
    exact ⟨S, inferInstance, ι, inferInstance, Ideal.span {(t - (sig : S) * (b : S)) ^ 2}, he,
      fun 𝔮 => (h 𝔮).1.trans (Ideal.span_singleton_le_iff_mem _).symm⟩
  have hWop : IsClosed Wᶜ := isClosed_of_forall_exists_isOpenImmersion_forall_mem_iff_le Wᶜ fun e => by
    obtain ⟨S, _, ι, _, t, he, h⟩ := hchart e
    exact ⟨S, inferInstance, ι, inferInstance,
      Ideal.span {∏ i ∈ Finset.Icc 1 sig, ((t - (sig : S) * (b : S)) ^ 2 - ((b : S) ^ 2 + 4 * (a : S)) * (i : S) ^ 2)}, he,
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
    obtain ⟨k, _, _, sk, hsk⟩ := WeilModuliU2LSteps.exists_isAlgClosed_ringHom_base_eq R' q
    have hpt : ∃ pt, (Spec.map (CommRingCat.ofHom sk) ≫ (cl R' φ L' g' hg i').1).base pt = ι.base 𝔮 :=
      ⟨default, (congrArg (cl R' φ L' g' hg i').1.base (hsk default)).trans h𝔮.symm⟩
    have hm := ((core 𝔮 R' φ L' g' hg i' k sk hpt).1).1 (hTC k sk)
    refine (hW _).2 fun R'' _ φ'' A'' f'' L'' g'' hg'' i'' k' _ _ sk' ⟨pt', hpt'⟩ => ?_
    exact ((core 𝔮 R'' φ'' L'' g'' hg'' i'' k' sk' ⟨pt', hpt'.trans h𝔮.symm⟩).1).2 hm

/-- (A3) for one `star` and one `X`: for `star` other than the conjugation, Rosati compatibility gives the trace
condition, from the dimension input `hT2` (when `g = 0` the tangent spaces are zero) and the positivity input `hpos`
for this `star` and this `X` only (when `g > 0` a Rosati compatible action over a nonzero ring forces `star` to be the
conjugation; a geometric point makes the ring nonzero). At `star` equal to the conjugation, `hpos` holds by `rfl`.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Grundlehren 302, §5.1, Thm. 5.1.8 (the Rosati
involution is positive; checked against source); Mumford, Abelian Varieties, 2nd ed. (1974), §21,
Thm. 1 (citation not checked against the text). -/
theorem trace_of_rosatiCompatible_of_not_conj_of_hpos
    (hT2 : ∀ {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
      (n : ℕ) [SmoothOfRelativeDimension n f] (k : Type) [Field k] (sk : S →+* k)
      (V : Type) [AddCommGroup V] [Module k V] (τ : V → SchemeHomOver (tangentBase k sk) f),
      Function.Injective τ →
      (∀ P : SchemeHomOver (tangentBase k sk) f, P ∈ Set.range τ ↔ IsTangentVector L k sk P) →
      (∀ v w : V, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) →
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
      Module.finrank k V = n)
    (star : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b)
    (hstar : ¬ ∀ x : QuadraticAlgebra ℤ a b, star x = Star.star x)
    (sig : ℕ) (hgsig : g = 2 * sig) (R : Type) [CommRing R] (X : PolarisedAbelianScheme g d n R)
    (hpos : 0 < g → ∀ (R' : Type) [CommRing R'] [Nontrivial R'] (φ : R →+* R') {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A),
        IsGroupPullback φ X.L L' g' → ∀ i' : WeilAction (QuadraticAlgebra ℤ a b) f' L',
        Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star →
        ∀ x : QuadraticAlgebra ℤ a b, star x = Star.star x)
    (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
    (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
    (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L')
    (hros : Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star) :
    (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
        (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
        (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
        (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
        (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
        (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
        ∀ (x : QuadraticAlgebra ℤ a b) (Φ : V →ₗ[k] V),
          (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
        ∀ m : ℤ, x + star x = (m : QuadraticAlgebra ℤ a b) →
          LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) := by
  intro k _ _ sk V _ _ _ τ hinj hrange hadd hsmul x Φ hΦ m hm
  rcases Nat.eq_zero_or_pos g with hg0 | hg0
  · have hV : Module.finrank k V = 0 :=
      (WeilModuliU2LSteps.finrank_eq_of_isGroupPullback hT2 X φ L' g' hg k sk V τ hinj hrange hadd hsmul).trans hg0
    have hs0 : sig = 0 := by omega
    have hz := finrank_zero_iff_forall_zero.mp hV
    rw [show Φ = 0 from LinearMap.ext fun v => hz _, map_zero, hs0]
    simp only [Nat.cast_zero, zero_mul, Int.cast_zero]
  · have : Nontrivial R' := sk.domain_nontrivial
    exact absurd (hpos hg0 R' φ L' g' hg i' hros) hstar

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
    (hpos : ∀ (star : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b) {g d n : ℕ}, 0 < g →
      ∀ (R : Type) [CommRing R] (X : PolarisedAbelianScheme g d n R)
        (R' : Type) [CommRing R'] [Nontrivial R'] (φ : R →+* R') {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A),
        IsGroupPullback φ X.L L' g' → ∀ i' : WeilAction (QuadraticAlgebra ℤ a b) f' L',
        Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star →
        ∀ x : QuadraticAlgebra ℤ a b, star x = Star.star x)
    (star : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b)
    (hstar : ¬ ∀ x : QuadraticAlgebra ℤ a b, star x = Star.star x)
    (sig : ℕ) (hgsig : g = 2 * sig) (R : Type) [CommRing R] (X : PolarisedAbelianScheme g d n R)
    (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
    (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
    (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L')
    (hros : Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star) :
    (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
        (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
        (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
        (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
        (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
        (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
        ∀ (x : QuadraticAlgebra ℤ a b) (Φ : V →ₗ[k] V),
          (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
        ∀ m : ℤ, x + star x = (m : QuadraticAlgebra ℤ a b) →
          LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) :=
  trace_of_rosatiCompatible_of_not_conj_of_hpos hT2 star hstar sig hgsig R X
    (by
      intro hg0 R' _ _ φ A' f' L' g' hg i' hros
      exact hpos star hg0 R X R' φ L' g' hg i' hros)
    R' φ L' g' hg i' hros

end TraceLocus

/-! ### The Rosati condition at one element and its finite sum -/

section Rosati

variable {O : Type} [CommRing O] {g d n : ℕ} {R : Type} [CommRing R]

/-- The Rosati condition at one element `b` is cut out, over every affine point `s : Spec R₀ → E`, by a finitely
generated ideal of `R₀`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the solution of
`GoodReductionJacobian.AbelianSchemePropertyBundle.exists_ideal_forall_rosatiCompatible_baseChange_iff_forall_map_eq_zero`
(Apache License 2.0; the step `key` and the iso chain `e₁`, `e₂`, at the universal action over `s` and an arbitrary
group pullback); ported FLT Thm.
`GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback`
and `AlgebraicGeometry.Polarisation.nonempty_mumfordBundle_pullback_iso_pullback_mumfordBundle_of_isPullback`. -/
theorem exists_ideal_fg_map_eq_bot_iff_rosatiCondAt
    (star : O → O)
    (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl)
    (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E) (b : O) :
    ∃ I : Ideal R₀, I.FG ∧
      ∀ (B : Type) [CommRing B] (ψ : R₀ →+* B) (φ : R →+* B) {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of B)} (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction O f' L'),
        (cl B φ L' g' hg i').1 = Spec.map (CommRingCat.ofHom ψ) ≫ s →
        (I.map ψ = ⊥ ↔ Polarisation.LocIsoOnBase (pullback.fst f' f' ≫ f')
          ((Scheme.Modules.pullback (pullback.lift (pullback.fst f' f') (pullback.snd f' f' ≫ i'.act b)
            (by rw [Category.assoc, i'.act_over]; exact pullback.condition))).obj
            (Polarisation.mumfordBundle f' L' ((Scheme.Modules.pullback g').obj X.pol)))
          ((Scheme.Modules.pullback (pullback.lift (pullback.fst f' f' ≫ i'.act (star b)) (pullback.snd f' f')
            (by rw [Category.assoc, i'.act_over]; exact pullback.condition))).obj
            (Polarisation.mumfordBundle f' L' ((Scheme.Modules.pullback g').obj X.pol)))) := by
  classical
  obtain ⟨ρ, i₀, hi₀⟩ := WeilModuliU2LSteps.exists_weilAction_cl_eq X E πE cl hE s
  have hρ : s ≫ πE = Spec.map (CommRingCat.ofHom ρ) := by
    rw [← hi₀]
    exact (cl R₀ ρ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X ρ) i₀).2
  let f₀ := pullback.snd X.f (Spec.map (CommRingCat.ofHom ρ))
  let g₀ := pullback.fst X.f (Spec.map (CommRingCat.ofHom ρ))
  have hw₀ : g₀ ≫ X.f = f₀ ≫ Spec.map (CommRingCat.ofHom ρ) := pullback.condition
  have hA₀ : AbelianSchemePropertyBundle R₀ f₀ :=
    X.bundle.of_isPullback (IsPullback.of_hasPullback X.f (Spec.map (CommRingCat.ofHom ρ)))
  have hX₀ := AbelianSchemePropertyBundle.prodStr_commRing hA₀ hA₀
  let gg₀ : pullback f₀ f₀ ⟶ pullback X.f X.f :=
    pullback.lift (pullback.fst f₀ f₀ ≫ g₀) (pullback.snd f₀ f₀ ≫ g₀)
      (by rw [Category.assoc, Category.assoc, hw₀, ← Category.assoc, pullback.condition, Category.assoc])
  let Λ := Polarisation.mumfordBundle X.f X.L X.pol
  have hΛ : Scheme.Modules.IsInvertible Λ := WeilModuliU2LRosatiSteps.isInvertible_mumfordBundle X.f X.L X.pol X.pol_isInvertible
  let Λ₀ := (Scheme.Modules.pullback gg₀).obj Λ
  have hΛ₀ : Scheme.Modules.IsInvertible Λ₀ := hΛ.pullback _
  let sS : pullback f₀ f₀ ⟶ pullback f₀ f₀ :=
    pullback.lift (pullback.fst f₀ f₀) (pullback.snd f₀ f₀ ≫ i₀.act b)
      (by rw [Category.assoc, i₀.act_over]; exact pullback.condition)
  let sS' : pullback f₀ f₀ ⟶ pullback f₀ f₀ :=
    pullback.lift (pullback.fst f₀ f₀ ≫ i₀.act (star b)) (pullback.snd f₀ f₀)
      (by rw [Category.assoc, i₀.act_over]; exact pullback.condition)
  obtain ⟨Z, ι, hι, hlfp, hZ⟩ :=
    AbelianSchemePropertyBundle.exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback
      ((X.L.baseChange (Spec.map (CommRingCat.ofHom ρ))).prod (X.L.baseChange (Spec.map (CommRingCat.ofHom ρ))))
      hX₀ ((Scheme.Modules.pullback sS).obj Λ₀) ((Scheme.Modules.pullback sS').obj Λ₀)
      (hΛ₀.pullback _) (hΛ₀.pullback _)
  obtain ⟨J, hJfg, hJ⟩ := WeilModuliU2LSteps.exists_ideal_fg_of_isClosedImmersion (hj := hι) (hlfp := hlfp) ι
  refine ⟨J, hJfg, ?_⟩
  intro B _ ψ φ A' f' L' g' hg i' hcl
  have e : φ = ψ.comp ρ := by
    have h1 : Spec.map (CommRingCat.ofHom φ) = Spec.map (CommRingCat.ofHom (ψ.comp ρ)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hρ, ← Category.assoc, ← hcl, (cl B φ L' g' hg i').2]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  subst e
  have hw : g' ≫ X.f = f' ≫ Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom ρ) := by
    rw [WeilModuliU2LChartSteps.Spec_map_comp_of_comp_eq ρ (ψ.comp ρ) ψ rfl]
    exact (WeilModuliU2LChartSteps.isPullback_of_isGroupPullback hg).w
  obtain ⟨h, hfst, hsnd⟩ : ∃ h : A' ⟶ pullback X.f (Spec.map (CommRingCat.ofHom ρ)),
      h ≫ pullback.fst X.f (Spec.map (CommRingCat.ofHom ρ)) = g' ∧
      h ≫ pullback.snd X.f (Spec.map (CommRingCat.ofHom ρ)) = f' ≫ Spec.map (CommRingCat.ofHom ψ) :=
    ⟨pullback.lift g' (f' ≫ Spec.map (CommRingCat.ofHom ψ)) (by rw [hw, Category.assoc]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hsq : IsPullback h f' (pullback.snd X.f (Spec.map (CommRingCat.ofHom ρ)))
      (Spec.map (CommRingCat.ofHom ψ)) := by
    refine IsPullback.of_right ?_ hsnd (IsPullback.of_hasPullback X.f (Spec.map (CommRingCat.ofHom ρ)))
    rw [hfst, WeilModuliU2LChartSteps.Spec_map_comp_of_comp_eq ρ (ψ.comp ρ) ψ rfl]
    exact WeilModuliU2LChartSteps.isPullback_of_isGroupPullback hg
  have hh : IsGroupPullback ψ (X.L.baseChange (Spec.map (CommRingCat.ofHom ρ))) L' h := by
    obtain ⟨_, hmul⟩ := id hg
    refine ⟨hsq, fun t P Q => ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, hfst, hmul t P Q, RelativeGroupLaw.baseChange_mul,
        RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst,
        WeilModuliU2LChartSteps.mul_val_congr X.L (show t ≫ Spec.map (CommRingCat.ofHom (ψ.comp ρ)) =
          (t ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom ρ) by
            rw [Category.assoc, WeilModuliU2LChartSteps.Spec_map_comp_of_comp_eq ρ (ψ.comp ρ) ψ rfl])]
      congr 2 <;> apply Subtype.ext <;>
        simp only [RelativeGroupLaw.baseChangePointToBase_coe, Category.assoc, hfst]
    · rw [Category.assoc, hsnd, ← Category.assoc, (L'.mul t P Q).2, (RelativeGroupLaw.mul _ _ _ _).2]
  have hi' : WeilModuliU2LChartSteps.pullbackAction hh i₀ = i' := by
    apply hE.cl_injective B (ψ.comp ρ) L' g' hg
    apply Subtype.ext
    rw [hcl, ← hi₀]
    exact hE.cl_comp R₀ ρ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X ρ) i₀ B ψ L' g' hg
      (WeilModuliU2LChartSteps.pullbackAction hh i₀) h hh hfst
      (fun x => WeilModuliU2LChartSteps.pullbackAction_act_comp hh i₀ x)
  have hact : ∀ x, i'.act x ≫ h = h ≫ i₀.act x := by
    intro x
    rw [← hi']
    exact WeilModuliU2LChartSteps.pullbackAction_act_comp hh i₀ x
  obtain ⟨hgP, hgmul⟩ := id hg
  obtain ⟨eΛ⟩ :=
    Polarisation.nonempty_mumfordBundle_pullback_iso_pullback_mumfordBundle_of_isPullback R B (ψ.comp ρ)
      X.f X.L f' L' g' hgP (fun t' P Q => hgmul t' P Q) X.pol X.pol_isInvertible
  let gg' : pullback f' f' ⟶ pullback X.f X.f :=
    pullback.lift (pullback.fst f' f' ≫ g') (pullback.snd f' f' ≫ g')
      (by rw [Category.assoc, Category.assoc, hgP.w, ← Category.assoc, pullback.condition, Category.assoc])
  let gg : pullback f' f' ⟶ pullback f₀ f₀ :=
    pullback.lift (pullback.fst f' f' ≫ h) (pullback.snd f' f' ≫ h)
      (by rw [Category.assoc, Category.assoc, hsq.w, ← Category.assoc, pullback.condition, Category.assoc])
  have hgg : IsPullback gg (pullback.fst f' f' ≫ f') (pullback.fst f₀ f₀ ≫ f₀) (Spec.map (CommRingCat.ofHom ψ)) :=
    WeilModuliU2LRosatiSteps.isPullback_prod_lift hsq
  let sR : pullback f' f' ⟶ pullback f' f' :=
    pullback.lift (pullback.fst f' f') (pullback.snd f' f' ≫ i'.act b)
      (by rw [Category.assoc, i'.act_over]; exact pullback.condition)
  let sR' : pullback f' f' ⟶ pullback f' f' :=
    pullback.lift (pullback.fst f' f' ≫ i'.act (star b)) (pullback.snd f' f')
      (by rw [Category.assoc, i'.act_over]; exact pullback.condition)
  have hc : sR ≫ gg' = gg ≫ sS ≫ gg₀ := by
    apply pullback.hom_ext <;>
      simp only [sR, gg', gg, sS, gg₀, g₀, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, ← hfst, reassoc_of% (hact b)]
  have hc' : sR' ≫ gg' = gg ≫ sS' ≫ gg₀ := by
    apply pullback.hom_ext <;>
      simp only [sR', gg', gg, sS', gg₀, g₀, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, ← hfst, reassoc_of% (hact (star b))]
  have e₁ : (Scheme.Modules.pullback sR).obj (Polarisation.mumfordBundle f' L' ((Scheme.Modules.pullback g').obj X.pol)) ≅
      (Scheme.Modules.pullback gg).obj ((Scheme.Modules.pullback sS).obj Λ₀) :=
    (Scheme.Modules.pullback sR).mapIso eΛ ≪≫ (Scheme.Modules.pullbackComp sR gg').app Λ ≪≫
      (Scheme.Modules.pullbackCongr hc).app Λ ≪≫ ((Scheme.Modules.pullbackComp gg (sS ≫ gg₀)).app Λ).symm ≪≫
      (Scheme.Modules.pullback gg).mapIso ((Scheme.Modules.pullbackComp sS gg₀).app Λ).symm
  have e₂ : (Scheme.Modules.pullback sR').obj (Polarisation.mumfordBundle f' L' ((Scheme.Modules.pullback g').obj X.pol)) ≅
      (Scheme.Modules.pullback gg).obj ((Scheme.Modules.pullback sS').obj Λ₀) :=
    (Scheme.Modules.pullback sR').mapIso eΛ ≪≫ (Scheme.Modules.pullbackComp sR' gg').app Λ ≪≫
      (Scheme.Modules.pullbackCongr hc').app Λ ≪≫ ((Scheme.Modules.pullbackComp gg (sS' ≫ gg₀)).app Λ).symm ≪≫
      (Scheme.Modules.pullback gg).mapIso ((Scheme.Modules.pullbackComp sS' gg₀).app Λ).symm
  exact (hJ B ψ).symm.trans ((hZ B ψ gg hgg).trans (WeilModuliU2LRosatiSteps.locIso_congr _ e₁ e₂).symm)

/-- (A2.ros) assembled: given a finite set `F` of elements whose Rosati conditions imply Rosati compatibility on every
group pullback of `X` (the  step (A2.fin) `WeilModuli.weilAction_exists_finset_rosatiCompatible_of_forall_mem`),
Rosati compatibility is, over every affine point of `E`, the vanishing of a finitely generated ideal (the text of the
former  step `WeilModuli.weilAction_exists_ideal_fg_map_eq_bot_iff_rosatiCompatible`).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the solution of
`GoodReductionJacobian.AbelianSchemePropertyBundle.exists_ideal_forall_rosatiCompatible_baseChange_iff_forall_map_eq_zero`
(Apache License 2.0; its final step, with the finite sum of the ideals in place of the family); Mathlib
`Submodule.fg_finset_sup`, `Ideal.map_eq_bot_iff_le_ker`, `Finset.sup_le_iff` (checked against Mathlib source). -/
theorem exists_ideal_fg_map_eq_bot_iff_rosatiCompatible_of_finset
    (star : O → O) (R : Type) [CommRing R]
    (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl)
    (hfin : ∃ F : Finset O, ∀ (R' : Type) [CommRing R'] (φ : R →+* R')
      {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A)
      (_ : IsGroupPullback φ X.L L' g') (i' : WeilAction O f' L'),
      (∀ b ∈ F, Polarisation.LocIsoOnBase (pullback.fst f' f' ≫ f')
        ((Scheme.Modules.pullback (pullback.lift (pullback.fst f' f') (pullback.snd f' f' ≫ i'.act b)
          (by rw [Category.assoc, i'.act_over]; exact pullback.condition))).obj
          (Polarisation.mumfordBundle f' L' ((Scheme.Modules.pullback g').obj X.pol)))
        ((Scheme.Modules.pullback (pullback.lift (pullback.fst f' f' ≫ i'.act (star b)) (pullback.snd f' f')
          (by rw [Category.assoc, i'.act_over]; exact pullback.condition))).obj
          (Polarisation.mumfordBundle f' L' ((Scheme.Modules.pullback g').obj X.pol)))) →
      Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star) :
    ∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), ∃ I : Ideal R₀, I.FG ∧
      ∀ (B : Type) [CommRing B] (ψ : R₀ →+* B) (φ : R →+* B) {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of B)} (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction O f' L'),
        (cl B φ L' g' hg i').1 = Spec.map (CommRingCat.ofHom ψ) ≫ s →
        (I.map ψ = ⊥ ↔ Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act
          i'.act_over star) := by
  intro R₀ _ s
  obtain ⟨F, hF⟩ := hfin
  choose I hIfg hI using fun b => exists_ideal_fg_map_eq_bot_iff_rosatiCondAt star X E πE cl hE R₀ s b
  refine ⟨F.sup I, Submodule.fg_finset_sup F I (fun b _ => hIfg b), ?_⟩
  intro B _ ψ φ A' f' L' g' hg i' hcl
  rw [Ideal.map_eq_bot_iff_le_ker, Finset.sup_le_iff]
  constructor
  · intro hle
    exact hF B φ L' g' hg i' fun b hb =>
      (hI b B ψ φ L' g' hg i' hcl).1 ((Ideal.map_eq_bot_iff_le_ker ψ).2 (hle b hb))
  · intro hros b _
    exact (Ideal.map_eq_bot_iff_le_ker ψ).1 ((hI b B ψ φ L' g' hg i' hcl).2 (hros b))

end Rosati

/-! ### The Rosati and symmetry locus -/

section PolLocus

variable {O : Type} [CommRing O] {g d n : ℕ} {R : Type} [CommRing R]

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
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl)
    (P : ∀ (B : Type) [CommRing B] (φ : R →+* B) {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of B)}
      (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
      WeilAction O f' L' → Prop)
    (hP : ∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), ∃ I : Ideal R₀, I.FG ∧
      ∀ (B : Type) [CommRing B] (ψ : R₀ →+* B) (φ : R →+* B) {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of B)} (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction O f' L'),
        (cl B φ L' g' hg i').1 = Spec.map (CommRingCat.ofHom ψ) ≫ s →
        (I.map ψ = ⊥ ↔ P B φ L' g' hg i')) :
    ∃ I : ∀ (R₀ : Type) [CommRing R₀], (Spec (CommRingCat.of R₀) ⟶ E) → Ideal R₀,
      (∀ (R₀ R₁ : Type) [CommRing R₀] [CommRing R₁] (ψ : R₀ →+* R₁) (s : Spec (CommRingCat.of R₀) ⟶ E),
        I R₁ (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (I R₀ s).map ψ) ∧
      (∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), (I R₀ s).FG) ∧
      (∀ (B : Type) [CommRing B] (φ : R →+* B) {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of B)}
        (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction O f' L'),
        I B (cl B φ L' g' hg i').1 = ⊥ ↔ P B φ L' g' hg i') := by
  choose I hI using hP
  refine ⟨I, ?_, fun R₀ _ s => (hI R₀ s).1, ?_⟩
  · intro R₀ R₁ _ _ ψ s
    refine WeilModuliU2LSteps.ideal_eq_of_forall_map_eq_bot_iff _ _ fun B _ ψ' => ?_
    obtain ⟨ρ, i', hcl⟩ := WeilModuliU2LSteps.exists_weilAction_cl_eq X E πE cl hE
      (Spec.map (CommRingCat.ofHom ψ') ≫ Spec.map (CommRingCat.ofHom ψ) ≫ s)
    have hcl' : (cl B ρ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X ρ) i').1 =
        Spec.map (CommRingCat.ofHom (ψ'.comp ψ)) ≫ s :=
      hcl.trans (by rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc])
    rw [Ideal.map_map, (hI R₁ _).2 B ψ' ρ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X ρ) i' hcl,
      (hI R₀ s).2 B (ψ'.comp ψ) ρ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X ρ) i' hcl']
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
    (star : O → O)
    (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl)
    (hros : ∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), ∃ I : Ideal R₀, I.FG ∧
      ∀ (B : Type) [CommRing B] (ψ : R₀ →+* B) (φ : R →+* B) {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of B)} (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction O f' L'),
        (cl B φ L' g' hg i').1 = Spec.map (CommRingCat.ofHom ψ) ≫ s →
        (I.map ψ = ⊥ ↔ Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act
          i'.act_over star))
    (hsym : ∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), ∃ I : Ideal R₀, I.FG ∧
      ∀ (B : Type) [CommRing B] (ψ : R₀ →+* B) (φ : R →+* B) {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of B)} (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction O f' L'),
        (cl B φ L' g' hg i').1 = Spec.map (CommRingCat.ofHom ψ) ≫ s →
        (I.map ψ = ⊥ ↔ Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol))) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ E), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction O f' L'),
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

variable {O : Type} [CommRing O] {g d n : ℕ} {R : Type} [CommRing R]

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
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE) :
    ∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), ∃ I : Ideal R₀, I.FG ∧
      ∀ (B : Type) [CommRing B] (ψ : R₀ →+* B) (φ : R →+* B) {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of B)} (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction O f' L'),
        (cl B φ L' g' hg i').1 = Spec.map (CommRingCat.ofHom ψ) ≫ s →
        (I.map ψ = ⊥ ↔ Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol)) := by
  obtain ⟨Z, ι, hι, hlfp, hZ⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback
      X.L X.bundle ((Scheme.Modules.pullback (Polarisation.negMor X.f X.L)).obj X.pol) X.pol
      (Scheme.Modules.IsInvertible.pullback _ X.pol_isInvertible) X.pol_isInvertible
  obtain ⟨J, hJfg, hJ⟩ := WeilModuliU2LSteps.exists_ideal_fg_of_isClosedImmersion (hj := hι) (hlfp := hlfp) ι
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
    (WeilModuliU2LSteps.isSymmetric_iff_locIsoOnBase_of_isGroupPullback φ X.L L' hg X.pol).symm)

end SymLocus

/-! ### The Rosati and symmetry locus over a Noetherian base, without a finite Rosati test -/

section NoetherianLocus

variable {O : Type} [CommRing O] {g d n : ℕ} {R : Type} [CommRing R]

/-- A condition on realizations cut out on every affine point of `E` by an ideal (not necessarily finitely generated),
compatibly with the realizations over that point, gives a natural family of ideals whose vanishing at a classifying
map is the condition (`exists_ideal_natural_of_chart` without finite generation).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the naturality step (`ideal_eq_of_forall_map_eq_bot_iff`
with the realizations from `cl_surjective`) of the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two`
(checked against source); finite generation is not used there. -/
theorem exists_ideal_natural_of_forall (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0})
    (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl)
    (P : ∀ (B : Type) [CommRing B] (φ : R →+* B) {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of B)}
      (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
      WeilAction O f' L' → Prop)
    (hP : ∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), ∃ I : Ideal R₀,
      ∀ (B : Type) [CommRing B] (ψ : R₀ →+* B) (φ : R →+* B) {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of B)} (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction O f' L'),
        (cl B φ L' g' hg i').1 = Spec.map (CommRingCat.ofHom ψ) ≫ s →
        (I.map ψ = ⊥ ↔ P B φ L' g' hg i')) :
    ∃ I : ∀ (R₀ : Type) [CommRing R₀], (Spec (CommRingCat.of R₀) ⟶ E) → Ideal R₀,
      (∀ (R₀ R₁ : Type) [CommRing R₀] [CommRing R₁] (ψ : R₀ →+* R₁) (s : Spec (CommRingCat.of R₀) ⟶ E),
        I R₁ (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (I R₀ s).map ψ) ∧
      (∀ (B : Type) [CommRing B] (φ : R →+* B) {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of B)}
        (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction O f' L'),
        I B (cl B φ L' g' hg i').1 = ⊥ ↔ P B φ L' g' hg i') := by
  choose I hI using hP
  refine ⟨I, ?_, ?_⟩
  · intro R₀ R₁ _ _ ψ s
    refine WeilModuliU2LSteps.ideal_eq_of_forall_map_eq_bot_iff _ _ fun B _ ψ' => ?_
    obtain ⟨ρ, i', hcl⟩ := WeilModuliU2LSteps.exists_weilAction_cl_eq X E πE cl hE
      (Spec.map (CommRingCat.ofHom ψ') ≫ Spec.map (CommRingCat.ofHom ψ) ≫ s)
    have hcl' : (cl B ρ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X ρ) i').1 =
        Spec.map (CommRingCat.ofHom (ψ'.comp ψ)) ≫ s :=
      hcl.trans (by rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc])
    rw [Ideal.map_map, hI R₁ _ B ψ' ρ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X ρ) i' hcl,
      hI R₀ s B (ψ'.comp ψ) ρ _ _ (WeilModuliU2LSteps.isGroupPullback_baseChange X ρ) i' hcl']
  · intro B _ φ A' f' L' g' hg i'
    have h := hI B (cl B φ L' g' hg i').1 B (RingHom.id B) φ L' g' hg i'
      (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])
    rwa [Ideal.map_id] at h

/-- Rosati compatibility is, over every affine point of `E`, the vanishing of one ideal: the supremum over all `b` of
the Rosati ideals at one element (`exists_ideal_fg_map_eq_bot_iff_rosatiCondAt`). The supremum need not be finitely
generated; over a Noetherian chart it is.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`GoodReductionJacobian.AbelianSchemePropertyBundle.exists_ideal_forall_rosatiCompatible_baseChange_iff_forall_map_eq_zero`
(`Theorems/…_exists_ideal_forall_rosatiCompatible_baseChange_iff_forall_map_eq_zero.lean`, ported; the family of ideals
`J : I → Ideal S`, one for each element); Mathlib `Ideal.map_eq_bot_iff_le_ker`, `iSup_le_iff` (checked against
Mathlib source). -/
theorem exists_ideal_map_eq_bot_iff_rosatiCompatible (star : O → O)
    (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl) :
    ∀ (R₀ : Type) [CommRing R₀] (s : Spec (CommRingCat.of R₀) ⟶ E), ∃ I : Ideal R₀,
      ∀ (B : Type) [CommRing B] (ψ : R₀ →+* B) (φ : R →+* B) {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of B)} (L' : RelativeGroupLaw B f') (g' : A' ⟶ X.A)
        (hg : IsGroupPullback φ X.L L' g') (i' : WeilAction O f' L'),
        (cl B φ L' g' hg i').1 = Spec.map (CommRingCat.ofHom ψ) ≫ s →
        (I.map ψ = ⊥ ↔ Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act
          i'.act_over star) := by
  intro R₀ _ s
  choose I _ hI using fun b => exists_ideal_fg_map_eq_bot_iff_rosatiCondAt star X E πE cl hE R₀ s b
  refine ⟨⨆ b, I b, ?_⟩
  intro B _ ψ φ A' f' L' g' hg i' hcl
  rw [Ideal.map_eq_bot_iff_le_ker, iSup_le_iff]
  constructor
  · intro hle b
    exact (hI b B ψ φ L' g' hg i' hcl).1 ((Ideal.map_eq_bot_iff_le_ker ψ).2 (hle b))
  · intro hros b
    exact (Ideal.map_eq_bot_iff_le_ker ψ).1 ((hI b B ψ φ L' g' hg i' hcl).2 (hros b))

/-- (A2) over a Noetherian base: when `R` is Noetherian and `πE` is locally of finite presentation, Rosati
compatibility and symmetry cut a closed subscheme of `E`, locally of finite presentation, with no finite Rosati test.
The Rosati ideal is the supremum over all elements (`exists_ideal_map_eq_bot_iff_rosatiCompatible`), glued by FLT's
`Scheme.exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot` (no finite generation); `E` is locally
Noetherian, so the closed immersion is locally of finite presentation.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.Scheme.exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot` (ported) and the route of
`GoodReductionJacobian.AbelianSchemePropertyBundle.exists_ideal_forall_rosatiCompatible_baseChange_iff_forall_map_eq_zero`
(Noetherian base, one ideal for each element; ported); Mathlib `LocallyOfFiniteType.isLocallyNoetherian` and the
instance `LocallyOfFinitePresentation` of a morphism locally of finite type to a locally Noetherian scheme
(`Mathlib/AlgebraicGeometry/Noetherian.lean`; checked against Mathlib source). -/
theorem exists_isClosedImmersion_iff_rosatiCompatible_and_isSymmetric_of_isNoetherianRing
    (star : O → O) (R : Type) [CommRing R] [IsNoetherianRing R]
    (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (hElfp : LocallyOfFinitePresentation πE)
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ E), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction O f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z, y ≫ ι = (cl R' φ L' g' hg i').1) ↔
          (Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol))) := by
  obtain ⟨I₁, hI₁n, hI₁⟩ := exists_ideal_natural_of_forall X E πE cl hE
    (fun B _ φ A' f' L' g' _ i' =>
      Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star)
    (exists_ideal_map_eq_bot_iff_rosatiCompatible star X E πE cl hE)
  obtain ⟨I₂, hI₂n, -, hI₂⟩ := exists_ideal_natural_of_chart X E πE cl hE
    (fun B _ φ A' f' L' g' _ _ => Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol))
    (exists_ideal_fg_map_eq_bot_iff_isSymmetric X E πE cl)
  obtain ⟨Z, ι, hι, hZ⟩ :=
    Scheme.exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot E
      (fun R₀ _ s => I₁ R₀ s ⊔ I₂ R₀ s)
      (fun R₀ R₁ _ _ ψ s => by simp only [hI₁n, hI₂n, Ideal.map_sup])
  have := hElfp
  have := hι
  have : IsLocallyNoetherian E := LocallyOfFiniteType.isLocallyNoetherian πE
  refine ⟨Z, ι, hι, inferInstance, fun R' _ φ A' f' L' g' hg i' => ?_⟩
  exact (hZ R' _).trans (sup_eq_bot_iff.trans (and_congr (hI₁ R' φ L' g' hg i') (hI₂ R' φ L' g' hg i')))

end NoetherianLocus

/-! ### The case split on `star` -/

/-- The closed Weil locus from the trace locus (`hA1`, when `star` is the conjugation), the Rosati and symmetry locus
(`hA2`) and the trace condition on the Rosati locus (`hA3`, when `star` is not the conjugation).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two.lean`),
its proof `F77B.mainF77` (`P2M/Sol` file; checked against source), with the Rosati and symmetry locus in place of the
canonical polarisation chart and a case split on `star`. -/
theorem exists_isClosedImmersion_of_loci {O : Type} [CommRing O] (conj : O → O)
    (star : O → O) (sig : ℕ) {g d n : ℕ}
    (R : Type) [CommRing R] (X : PolarisedAbelianScheme g d n R)
    (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (O) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hA1 : (∀ x : O, star x = conj x) →
      ∃ U : E.Opens, IsClosed (U : Set E) ∧
        ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
          (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
          (i' : WeilAction (O) f' L'),
          (Set.range (cl R' φ L' g' hg i').1.base ⊆ (U : Set E) ↔
          (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : O) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + star x = (m : O) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k))))
    (hA2 : ∃ (Z₂ : Scheme.{0}) (ι₂ : Z₂ ⟶ E), IsClosedImmersion ι₂ ∧ LocallyOfFinitePresentation ι₂ ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (O) f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z₂, y ≫ ι₂ = (cl R' φ L' g' hg i').1) ↔
          (Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol))))
    (hA3 : (¬ ∀ x : O, star x = conj x) →
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (_hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (O) f' L'),
        Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star →
          (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : O) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + star x = (m : O) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k))) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ E), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (O) f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z, y ≫ ι = (cl R' φ L' g' hg i').1) ↔
          ((∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : O) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + star x = (m : O) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ∧
            Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol))) := by
  obtain ⟨Z₂, ι₂, hι₂c, hι₂l, hZ₂⟩ := hA2
  by_cases hconj : ∀ x : O, star x = conj x
  · obtain ⟨U, hUc, hU⟩ := hA1 hconj
    have hUι : IsClosedImmersion U.ι :=
      IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hUc)
    have hsndc : IsClosedImmersion (pullback.snd U.ι ι₂) := inferInstance
    have hsndl : LocallyOfFinitePresentation (pullback.snd U.ι ι₂) := inferInstance
    refine ⟨pullback U.ι ι₂, pullback.snd U.ι ι₂ ≫ ι₂, inferInstance, inferInstance,
      fun R' _ φ A' f' L' g' hg i' => ?_⟩
    have hU' := hU R' φ L' g' hg i'
    have hZ₂' := hZ₂ R' φ L' g' hg i'
    constructor
    · rintro ⟨y, hy⟩
      have hcl : (cl R' φ L' g' hg i').1 = (y ≫ pullback.fst U.ι ι₂) ≫ U.ι := by
        rw [← hy, Category.assoc, pullback.condition]
      have hsub : Set.range (cl R' φ L' g' hg i').1.base ⊆ (U : Set E) := by
        rw [hcl]
        exact WeilModuliU2LocusSteps.range_comp_ι_subset U _
      exact ⟨hU'.mp hsub, hZ₂'.mp ⟨y ≫ pullback.snd U.ι ι₂, by rw [Category.assoc]; exact hy⟩⟩
    · rintro ⟨htr, hros, hsym⟩
      obtain ⟨y₂, hy₂⟩ := hZ₂'.mpr ⟨hros, hsym⟩
      have hsub : Set.range (cl R' φ L' g' hg i').1.base ⊆ Set.range U.ι.base := by
        rw [Scheme.Opens.range_ι]
        exact hU'.mpr htr
      have hσ₀ : IsOpenImmersion.lift U.ι (cl R' φ L' g' hg i').1 hsub ≫ U.ι = (cl R' φ L' g' hg i').1 :=
        IsOpenImmersion.lift_fac _ _ _
      refine ⟨pullback.lift (IsOpenImmersion.lift U.ι (cl R' φ L' g' hg i').1 hsub) y₂ (hσ₀.trans hy₂.symm), ?_⟩
      rw [← Category.assoc, pullback.lift_snd, hy₂]
  · refine ⟨Z₂, ι₂, hι₂c, hι₂l, fun R' _ φ A' f' L' g' hg i' => ?_⟩
    rw [hZ₂ R' φ L' g' hg i']
    constructor
    · rintro ⟨hros, hsym⟩
      exact ⟨hA3 hconj R' φ L' g' hg i' hros, hros, hsym⟩
    · rintro ⟨-, hros, hsym⟩
      exact ⟨hros, hsym⟩

/-! ### The closed Weil locus at `QuadraticAlgebra ℤ a b` from the two geometric inputs -/

/-- The closed Weil locus for actions of the order `QuadraticAlgebra ℤ a b` from a Rosati and symmetry locus `hA2`
(closed, locally of finite presentation) and the positivity input `hpos` for this `star` and this `X` only. Every
other step is built: the trace locus (`exists_opens_isClosed_range_subset_iff_trace_of_steps`), the trace condition on
the Rosati locus when `star` is not the conjugation (`trace_of_rosatiCompatible_of_not_conj_of_hpos`), and
`exists_isClosedImmersion_of_loci`. Its two uses: the canonical general statement (`hA2` from a finite Rosati test,
`hpos` from the positivity open) and the conjugation corollary over a Noetherian base (`hA2` from
`exists_isClosedImmersion_iff_rosatiCompatible_and_isSymmetric_of_isNoetherianRing`, `hpos` by `rfl`).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two.lean`;
checked against source), adapted from lattice actions of a quaternion order to Weil actions of a quadratic order. -/
theorem exists_isClosedImmersion_iff_weilConditions_of_rosatiLocus (a b : ℤ)
    (star : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b)
    (sig : ℕ) {g d n : ℕ} (hgsig : g = 2 * sig) (R : Type) [CommRing R]
    (hD : IsUnit ((b ^ 2 + 4 * a : ℤ) : R))
    (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → IsUnit ((p : ℕ) : R)) (X : PolarisedAbelianScheme g d n R)
    (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ a b) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ a b) X.L E πE cl)
    (hpos : 0 < g → ∀ (R' : Type) [CommRing R'] [Nontrivial R'] (φ : R →+* R') {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A),
        IsGroupPullback φ X.L L' g' → ∀ i' : WeilAction (QuadraticAlgebra ℤ a b) f' L',
        Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star →
        ∀ x : QuadraticAlgebra ℤ a b, star x = Star.star x)
    (hA2 : ∃ (Z₂ : Scheme.{0}) (ι₂ : Z₂ ⟶ E), IsClosedImmersion ι₂ ∧ LocallyOfFinitePresentation ι₂ ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z₂, y ≫ ι₂ = (cl R' φ L' g' hg i').1) ↔
          (Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol)))) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ E), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z, y ≫ ι = (cl R' φ L' g' hg i').1) ↔
          ((∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : QuadraticAlgebra ℤ a b) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + star x = (m : QuadraticAlgebra ℤ a b) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ∧
            Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol))) := by
  have hA1 := exists_opens_isClosed_range_subset_iff_trace_of_steps
    WeilModuliU2LTangentSteps.exists_injective_range_iff_isTangentVector
    WeilModuliU2LTangentSteps.finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension
    sig hgsig R hD hsig X E πE cl hE (exists_chart_trace_eq X E πE cl hE QuadraticAlgebra.omega)
  refine exists_isClosedImmersion_of_loci Star.star star sig R X E πE cl (fun hconj => ?_) hA2
    (fun hne R' _ φ A' f' L' g' hg i' hros =>
      trace_of_rosatiCompatible_of_not_conj_of_hpos
        WeilModuliU2LTangentSteps.finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension
        star hne sig hgsig R X hpos R' φ L' g' hg i' hros)
  have hstar : star = Star.star := funext hconj
  subst hstar
  exact hA1

/-- The closed Weil locus for actions of the order `QuadraticAlgebra ℤ a b` (`ω² = a + b ω`), when `g = 2 sig` and the
discriminant `b² + 4a` and every prime `p ≤ sig` are units on `R`, from the two geometric inputs that are not one step:
positivity of the Rosati involution (`hpos`: a Rosati compatible action over a nonzero ring with `g > 0` has `star`
equal to the conjugation) and a finite Rosati test (`hfin`: finitely many Rosati conditions imply Rosati compatibility
on every group pullback). Every other step is built: the trace locus is open and closed
(`exists_opens_isClosed_range_subset_iff_trace_of_steps` with the built (T1), (T2) and chart trace), the Rosati and
symmetry locus is closed and locally of finite presentation
(`exists_isClosedImmersion_iff_rosatiCompatible_and_isSymmetric_of_steps`), and `exists_isClosedImmersion_of_loci`
combines them. Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two.lean`;
checked against source), adapted from lattice actions of a quaternion order to Weil actions of a quadratic order. -/
theorem exists_isClosedImmersion_iff_weilConditions_of_steps (a b : ℤ)
    (hpos : ∀ (star : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b) {g d n : ℕ}, 0 < g →
      ∀ (R : Type) [CommRing R] (X : PolarisedAbelianScheme g d n R)
        (R' : Type) [CommRing R'] [Nontrivial R'] (φ : R →+* R') {A' : Scheme.{0}}
        {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A),
        IsGroupPullback φ X.L L' g' → ∀ i' : WeilAction (QuadraticAlgebra ℤ a b) f' L',
        Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star →
        ∀ x : QuadraticAlgebra ℤ a b, star x = Star.star x)
    (hfin : ∀ (star : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b) {g d n : ℕ} (R : Type) [CommRing R]
      (X : PolarisedAbelianScheme g d n R),
      ∃ F : Finset (QuadraticAlgebra ℤ a b), ∀ (R' : Type) [CommRing R'] (φ : R →+* R')
        {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A)
        (_ : IsGroupPullback φ X.L L' g') (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L'),
        (∀ y ∈ F, Polarisation.LocIsoOnBase (pullback.fst f' f' ≫ f')
          ((Scheme.Modules.pullback (pullback.lift (pullback.fst f' f') (pullback.snd f' f' ≫ i'.act y)
            (by rw [Category.assoc, i'.act_over]; exact pullback.condition))).obj
            (Polarisation.mumfordBundle f' L' ((Scheme.Modules.pullback g').obj X.pol)))
          ((Scheme.Modules.pullback (pullback.lift (pullback.fst f' f' ≫ i'.act (star y)) (pullback.snd f' f')
            (by rw [Category.assoc, i'.act_over]; exact pullback.condition))).obj
            (Polarisation.mumfordBundle f' L' ((Scheme.Modules.pullback g').obj X.pol)))) →
        Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star)
    (star : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b)
    (sig : ℕ) {g d n : ℕ} (hgsig : g = 2 * sig) (R : Type) [CommRing R]
    (hD : IsUnit ((b ^ 2 + 4 * a : ℤ) : R))
    (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → IsUnit ((p : ℕ) : R)) (X : PolarisedAbelianScheme g d n R)
    (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ a b) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ a b) X.L E πE cl) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ E), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z, y ≫ ι = (cl R' φ L' g' hg i').1) ↔
          ((∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : QuadraticAlgebra ℤ a b) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + star x = (m : QuadraticAlgebra ℤ a b) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ∧
            Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol))) :=
  exists_isClosedImmersion_iff_weilConditions_of_rosatiLocus a b star sig hgsig R hD hsig X E πE cl hE
    (by
      intro hg0 R' _ _ φ A' f' L' g' hg i' hros
      exact hpos star hg0 R X R' φ L' g' hg i' hros)
    (exists_isClosedImmersion_iff_rosatiCompatible_and_isSymmetric_of_steps star X E πE cl hE
      (exists_ideal_fg_map_eq_bot_iff_rosatiCompatible_of_finset star R X E πE cl hE (hfin star R X))
      (exists_ideal_fg_map_eq_bot_iff_isSymmetric X E πE cl))

end HodgeLean.Foundations.Library.Families.WeilModuliQuadraticLocusSteps

end
