module

public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocusDefs
public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceBase
public import HodgeLean.Foundations.Motives.ComplexManifoldDifferentiableAnalytic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-! # Holomorphic evaluations over a basic open

A family of `ℂ`-algebra evaluations `q₀ w : R₀ →ₐ[ℂ] ℂ`, holomorphic in `w` on a complex manifold,
and evaluations `q_s` of `Localization.Away s` over it (`EvaluationsOver`): the locus where `s`
does not vanish is open, and every element of the localization evaluates holomorphically there,
since it is `x / s ^ n` for some `x` and `n`. -/

public section

open scoped ContDiff Manifold
open HodgeLean.Foundations.Analytic

namespace HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus

/-- Evaluations over `Localization.Away s` are quotients `q₀ x / (q₀ s) ^ n` of the original
evaluations, with `x` and `n` depending only on the element of the localization.
Source: Atiyah–Macdonald, *Introduction to Commutative Algebra* (1969), Ch. 3 (every element of
`S⁻¹A` is `a / s`, here `s` a power of the inverted element); Mathlib v4.36.0, Lemma
`IsLocalization.Away.surj` (citation not checked against the text). -/
theorem evaluationsOver_away_eq_div {R₀ W : Type} [CommRing R₀] [Algebra ℂ R₀]
    {q₀ : W → R₀ →ₐ[ℂ] ℂ} (s : R₀)
    (q_s : {w // q₀ w s ≠ 0} → Localization.Away s →ₐ[ℂ] ℂ)
    (hq : EvaluationsOver (IsScalarTower.toAlgHom ℂ R₀ (Localization.Away s))
      (fun w ↦ q₀ w.val) q_s) (r : Localization.Away s) :
    ∃ (x : R₀) (n : ℕ), ∀ w, q_s w r = q₀ w.val x / q₀ w.val s ^ n := by
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj s r
  refine ⟨x, n, fun w ↦ ?_⟩
  have hw : ∀ y : R₀, q_s w (algebraMap R₀ (Localization.Away s) y) = q₀ w.val y :=
    fun y ↦ DFunLike.congr_fun (hq w) y
  have h := congrArg (q_s w) hx
  rw [map_mul, map_pow, hw, hw] at h
  rw [eq_div_iff (pow_ne_zero n w.property)]
  exact h

/-- **Holomorphic evaluations over a basic open.** On a complex manifold `M`, let
`q₀ w : R₀ →ₐ[ℂ] ℂ` be evaluations depending holomorphically on `w`, and let `q_s` be evaluations
of `Localization.Away s` over them on the locus where `s` does not vanish. That locus is open, and
every element of `Localization.Away s` evaluates holomorphically on it (structure sheaf of the
manifold space).
Source: Grauert–Remmert, *Coherent Analytic Sheaves* (1984), §1.1.5 (the holomorphic functions on
an open set form a ring, and `f / g` is holomorphic where `g` does not vanish); Atiyah–Macdonald,
*Introduction to Commutative Algebra* (1969), Ch. 3 (elements `a / s ^ n` of `A_s`)
(citation not checked against the text). -/
theorem evaluationsOver_away_holomorphic
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    [T2Space M] [SecondCountableTopology M]
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] {q₀ : M → R₀ →ₐ[ℂ] ℂ}
    (hhol : ∀ x, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun w : M ↦ q₀ w x))
    (s : R₀) (q_s : {w // q₀ w s ≠ 0} → Localization.Away s →ₐ[ℂ] ℂ)
    (hq : EvaluationsOver (IsScalarTower.toAlgHom ℂ R₀ (Localization.Away s))
      (fun w ↦ q₀ w.val) q_s) :
    IsOpen {w : M | q₀ w s ≠ 0} ∧
      ∀ r : Localization.Away s,
        (an_manifoldSpace E M).IsHolFun (fun x : {w : M | q₀ w s ≠ 0} ↦ q_s x r) := by
  have hcm : ∀ x, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun w : M ↦ q₀ w x) := fun x ↦
    HodgeLean.Foundations.Motives.complex_mdifferentiable_contMDiff_analytic E ℂ M _ (hhol x)
  have hU : IsOpen {w : M | q₀ w s ≠ 0} :=
    isOpen_ne_fun (hcm s).continuous continuous_const
  refine ⟨hU, fun r ↦ ?_⟩
  obtain ⟨x, n, hxn⟩ := evaluationsOver_away_eq_div s q_s hq r
  have hfun : (fun y : {w : M | q₀ w s ≠ 0} ↦ q_s y r) =
      fun y : {w : M | q₀ w s ≠ 0} ↦ ((fun w : M ↦ q₀ w x) / fun w : M ↦ q₀ w s ^ n) y.val :=
    funext fun y ↦ hxn y
  rw [hfun]
  refine (anb_manifold_isHolFun_iff _ hU).2 ?_
  exact ((hcm x).contMDiffOn).div₀ (((hcm s).pow n).contMDiffOn)
    fun w hw ↦ pow_ne_zero n hw

#print axioms evaluationsOver_away_eq_div
#print axioms evaluationsOver_away_holomorphic

end HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
