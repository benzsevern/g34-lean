module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Isomorphisms

public section

/-!
# `Hom_A(A n, M)` as the quotient of `M` by the kernel of `n`

PAPER: weil-qsqrt3-v1.5.tex §4, def:pt l.187-190 and the proof of lem:weiltype l.202
(`H_1(A_σ, ℚ) = Kv ⊗_K M ≅ M = Hom_{K[G]}(V_σ, H_1)`, read as `Hom_{ℚ[G]}(ℚ[G]e, H) ≅ eH`). The
generic algebra behind that identification, with the idempotent replaced by a quasi-idempotent `n`
(`n² = d n`, `d ≠ 0`) and `eH` replaced by the quotient `M ⧸ ker n`.

For a cyclic `A`-module `V = A · (n • w₀)` whose annihilator is the left annihilator of `n`,
evaluation at the generator `n • w₀`, followed by the quotient map `M → M ⧸ ker n`, is a bijection
`Hom_A(V, M) → M ⧸ ker n`. Consumer: unit A-2 (`actualIsotypicStalkPrym`), with `M` the stalk of
`R¹π̄_*(p_*ℚ)` and `n` the primitive numerator.
-/

namespace HodgeLean.Foundations.Library.AnnihilatorHom

/-- `Hom_A(V, M) ≅ M ⧸ ker n` for a cyclic module `V = A · (n • w₀)` with `ann(n • w₀) = ann_l(n)`
and a quasi-idempotent `n` (`n² = d n`, `d ≠ 0`): the map is `f ↦ [f (n • w₀)]`. Injective because
`f (n • w₀) = n • f w₀` and `n` acts on `n M` as the unit `d`; surjective through
`a • (n • w₀) ↦ a • (d⁻¹ n) • m`, well defined by `hann`.
Source: Curtis–Reiner, *Methods of Representation Theory I*, Wiley (1981), §3B
(`Hom_A(Ae, M) ≅ eM` for an idempotent `e`; citation not checked against the text). -/
theorem bijective_mk_eval_of_annihilator {A : Type} [Ring A] [Algebra ℚ A] {V M : Type}
    [AddCommGroup V] [Module A V] [AddCommGroup M] [Module A M] (K : AddSubgroup M) (n : A) (d : ℚ)
    (hd : d ≠ 0) (hn : n * n = algebraMap ℚ A d * n) (hK : ∀ m, m ∈ K ↔ n • m = 0) (w₀ : V)
    (hgen : Submodule.span A {n • w₀} = ⊤) (hann : ∀ a : A, a • n • w₀ = 0 → a * n = 0) :
    Function.Bijective (fun f : V →ₗ[A] M ↦ (QuotientAddGroup.mk (f (n • w₀)) : M ⧸ K)) := by
  have hinv : algebraMap ℚ A d⁻¹ * algebraMap ℚ A d = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  -- `n` acts on `n • z` as `algebraMap d`, which is invertible
  have hnn : ∀ z : M, n • n • z = 0 → n • z = 0 := by
    intro z hz
    rw [smul_smul, hn, mul_smul] at hz
    calc n • z = (algebraMap ℚ A d⁻¹ * algebraMap ℚ A d) • n • z := by rw [hinv, one_smul]
      _ = 0 := by rw [mul_smul, hz, smul_zero]
  constructor
  · intro f f' hff'
    have hq : -(f (n • w₀)) + f' (n • w₀) ∈ K := QuotientAddGroup.eq.mp hff'
    have he : -(f (n • w₀)) + f' (n • w₀) = n • (-(f w₀) + f' w₀) := by
      rw [map_smul, map_smul, smul_add, smul_neg]
    have hzero : -(f (n • w₀)) + f' (n • w₀) = 0 := by
      rw [he] at hq ⊢
      exact hnn _ ((hK _).mp hq)
    refine LinearMap.ext_on hgen ?_
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact neg_add_eq_zero.mp hzero
  · intro q
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hφ : Function.Surjective (LinearMap.toSpanSingleton A V (n • w₀)) := by
      rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range]
      exact hgen
    have hker : LinearMap.ker (LinearMap.toSpanSingleton A V (n • w₀)) ≤
        LinearMap.ker (LinearMap.toSpanSingleton A M ((algebraMap ℚ A d⁻¹ * n) • m)) := by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at ha ⊢
      rw [smul_smul, ← mul_assoc, ← Algebra.commutes, mul_assoc, hann a ha, mul_zero, zero_smul]
    refine ⟨(LinearMap.ker (LinearMap.toSpanSingleton A V (n • w₀))).liftQ
      (LinearMap.toSpanSingleton A M ((algebraMap ℚ A d⁻¹ * n) • m)) hker ∘ₗ
        ((LinearMap.toSpanSingleton A V (n • w₀)).quotKerEquivOfSurjective hφ).symm.toLinearMap, ?_⟩
    have hsymm : ((LinearMap.toSpanSingleton A V (n • w₀)).quotKerEquivOfSurjective hφ).symm
        (n • w₀) = Submodule.Quotient.mk 1 := by
      rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk,
        LinearMap.toSpanSingleton_apply_one]
    show QuotientAddGroup.mk (((LinearMap.ker (LinearMap.toSpanSingleton A V (n • w₀))).liftQ
      (LinearMap.toSpanSingleton A M ((algebraMap ℚ A d⁻¹ * n) • m)) hker)
        (((LinearMap.toSpanSingleton A V (n • w₀)).quotKerEquivOfSurjective hφ).symm (n • w₀))) =
          (QuotientAddGroup.mk m : M ⧸ K)
    rw [hsymm, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply_one, QuotientAddGroup.eq, hK,
      smul_add, smul_neg]
    have hnm : n • (algebraMap ℚ A d⁻¹ * n) • m = n • m := by
      rw [smul_smul, ← mul_assoc, ← Algebra.commutes, mul_assoc, hn, ← mul_assoc, hinv, one_mul]
    rw [hnm, neg_add_cancel]

end HodgeLean.Foundations.Library.AnnihilatorHom
