module

public import HodgeLean.Foundations.Program.G34Native.RationalSigmaGenerator
public import HodgeLean.Foundations.Library.Algebra.AnnihilatorHom
public import HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicPrymStalks

public section

/-!
# Checks for units R-c, R-d and R-f (`PrintedPrimitiveElement`, `RationalSigmaGenerator`)

Each new statement applied by name at concrete data:

* R-c: `printedPrimitiveElement_mul_self` gives the idempotent `e = d⁻¹ N` of def:pt; evaluation
  without it: `N ≠ 0` (from the rank of `σ(N)`); falsifier: the scalar `1` is wrong, `N * N ≠ N`.
* R-d: `rationalSigmaModule_primitiveGenerator` at the left ideal `ℚ[G] N` (R-f); falsifier: the
  trivial witness `w₀ = 0` does not generate.
* `printedSigmaModule_rationalSigmaModule` fed to `finitePresentation_of_rationalSigmaModule`;
  falsifier: the zero left ideal is not a rational σ-module.
* Joint satisfiability of R-a's hypotheses at the actual numerator: R-a
  (`bijective_mk_eval_of_annihilator`) with `n = N`, `d = printedPrimitiveDenominator` (R-c), the
  generator of R-d at `ℚ[G] N` (R-f), `M = ℚ[G]` and `K = ker(N ·)`.
-/

noncomputable section

open HodgeLean.Foundations.Library.SheafLocalSystem (RationalSigmaModule)

namespace HodgeLean.Foundations.Program.G34Native.RationalSigmaGeneratorChecks

/-- Evaluation without R-c's statement: the primitive numerator is nonzero in `ℚ[G]`, since
`σ(N)` has rank one. -/
theorem printedPrimitiveElement_ne_zero : printedPrimitiveElement ≠ 0 := by
  intro h
  have hr := RationalSigmaGenerator.finrank_range_printedPrimitiveElement
  rw [h, map_zero, LinearMap.range_zero, finrank_bot] at hr
  exact zero_ne_one hr

/-- R-c applied: `e = d⁻¹ N` is an idempotent of `ℚ[G]` (the element `e` of def:pt). -/
theorem printedPrimitiveIdempotent_mul_self :
    (algebraMap ℚ (MonoidAlgebra ℚ PrintedReflectionGroup) (printedPrimitiveDenominator : ℚ)⁻¹ *
        printedPrimitiveElement) *
      (algebraMap ℚ (MonoidAlgebra ℚ PrintedReflectionGroup) (printedPrimitiveDenominator : ℚ)⁻¹ *
        printedPrimitiveElement) =
    algebraMap ℚ (MonoidAlgebra ℚ PrintedReflectionGroup) (printedPrimitiveDenominator : ℚ)⁻¹ *
      printedPrimitiveElement := by
  have hd : (printedPrimitiveDenominator : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr printedPrimitiveDenominator_ne_zero
  rw [mul_assoc, ← mul_assoc printedPrimitiveElement, ← Algebra.commutes, mul_assoc,
    printedPrimitiveElement_mul_self, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    inv_mul_cancel_right₀ hd]

/-- Falsifier for R-c: the scalar `1` in place of `d` is wrong, `N * N ≠ N`. -/
theorem printedPrimitiveElement_mul_self_ne_self :
    printedPrimitiveElement * printedPrimitiveElement ≠ printedPrimitiveElement := by
  rw [printedPrimitiveElement_mul_self]
  intro h
  have h2 : 2 ≤ printedPrimitiveDenominator := by
    rw [printedPrimitiveDenominator]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (Nat.pos_of_ne_zero printedCharacterDenominator_ne_zero))
      (Nat.pos_of_ne_zero Fintype.card_ne_zero)
  have hd : (printedPrimitiveDenominator : ℚ) - 1 ≠ 0 := by
    intro h0
    have h2' : (2 : ℚ) ≤ (printedPrimitiveDenominator : ℚ) := by exact_mod_cast h2
    linarith
  have h1 : algebraMap ℚ (MonoidAlgebra ℚ PrintedReflectionGroup)
      ((printedPrimitiveDenominator : ℚ) - 1) * printedPrimitiveElement = 0 := by
    rw [map_sub, map_one, sub_mul, one_mul, h, sub_self]
  apply printedPrimitiveElement_ne_zero
  calc printedPrimitiveElement
      = algebraMap ℚ (MonoidAlgebra ℚ PrintedReflectionGroup)
          (((printedPrimitiveDenominator : ℚ) - 1)⁻¹ * ((printedPrimitiveDenominator : ℚ) - 1)) *
          printedPrimitiveElement := by
        rw [inv_mul_cancel₀ hd, map_one, one_mul]
    _ = algebraMap ℚ (MonoidAlgebra ℚ PrintedReflectionGroup)
          ((printedPrimitiveDenominator : ℚ) - 1)⁻¹ *
        (algebraMap ℚ (MonoidAlgebra ℚ PrintedReflectionGroup)
          ((printedPrimitiveDenominator : ℚ) - 1) * printedPrimitiveElement) := by
        rw [map_mul, mul_assoc]
    _ = 0 := by rw [h1, mul_zero]

/-- R-f applied: the left ideal `ℚ[G] N` is a simple `ℚ[G]`-module. -/
theorem printedSigmaModule_isSimple :
    IsSimpleModule (MonoidAlgebra ℚ PrintedReflectionGroup) printedSigmaModule :=
  printedSigmaModule_rationalSigmaModule.isSimple

/-- `ℚ[G] N` is finitely presented over `ℚ[G]` (`finitePresentation_of_rationalSigmaModule`). -/
theorem printedSigmaModule_finitePresentation :
    Module.FinitePresentation (MonoidAlgebra ℚ PrintedReflectionGroup) printedSigmaModule :=
  HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicPrymStalks.finitePresentation_of_rationalSigmaModule
    printedSigmaModule printedSigmaModule_rationalSigmaModule

/-- The printed rational σ-module is finite over `ℚ[G]`, as required by the W4 application.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm`, TeX l.468
(the σ-multiplicity uses `Hom_{K[G]}(V_σ, –)`; checked against source);
`printedSigmaModule_finitePresentation` and the Mathlib finite-presentation instance. -/
theorem printedSigmaModule_moduleFinite :
    Module.Finite (MonoidAlgebra ℚ PrintedReflectionGroup) printedSigmaModule := by
  have := printedSigmaModule_finitePresentation
  infer_instance

/-- Falsifier for R-f: the zero left ideal is not a rational σ-module (it is not simple). -/
theorem not_rationalSigmaModule_bot :
    ¬ RationalSigmaModule (⊥ : Submodule (MonoidAlgebra ℚ PrintedReflectionGroup)
      (MonoidAlgebra ℚ PrintedReflectionGroup)) := by
  intro h
  have := h.isSimple
  have hn := IsSimpleModule.nontrivial (MonoidAlgebra ℚ PrintedReflectionGroup)
    (⊥ : Submodule (MonoidAlgebra ℚ PrintedReflectionGroup) (MonoidAlgebra ℚ PrintedReflectionGroup))
  exact not_nontrivial_iff_subsingleton.mpr inferInstance hn

/-- R-d at the concrete rational σ-module `ℚ[G] N` of R-f. -/
theorem printedSigmaModule_primitiveGenerator :
    ∃ w₀ : printedSigmaModule, Submodule.span (MonoidAlgebra ℚ PrintedReflectionGroup)
        {printedPrimitiveElement • w₀} = ⊤ ∧
      ∀ a : MonoidAlgebra ℚ PrintedReflectionGroup, a • printedPrimitiveElement • w₀ = 0 →
        a * printedPrimitiveElement = 0 :=
  rationalSigmaModule_primitiveGenerator printedSigmaModule printedSigmaModule_rationalSigmaModule

/-- Falsifier for R-d: the trivial witness `w₀ = 0` does not generate `ℚ[G] N`. -/
theorem zero_not_primitiveGenerator :
    Submodule.span (MonoidAlgebra ℚ PrintedReflectionGroup)
      {printedPrimitiveElement • (0 : printedSigmaModule)} ≠ ⊤ := by
  have := printedSigmaModule_isSimple
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℚ PrintedReflectionGroup) printedSigmaModule
  rw [smul_zero, Submodule.span_singleton_eq_bot.mpr rfl]
  exact bot_ne_top

/-- Joint satisfiability of R-a's hypotheses at the actual numerator: with `n = N`,
`d = printedPrimitiveDenominator` (R-c), `w₀` the generator of R-d at `V = ℚ[G] N` (R-f),
`M = ℚ[G]` and `K = ker(N ·)`, evaluation at `N w₀` followed by the quotient map is a bijection
`Hom_{ℚ[G]}(ℚ[G] N, ℚ[G]) → ℚ[G] ⧸ ker(N ·)`. -/
theorem printedSigmaModule_bijective_mk_eval :
    ∃ w₀ : printedSigmaModule, Function.Bijective
      (fun f : printedSigmaModule →ₗ[MonoidAlgebra ℚ PrintedReflectionGroup]
          MonoidAlgebra ℚ PrintedReflectionGroup ↦
        (QuotientAddGroup.mk (f (printedPrimitiveElement • w₀)) :
          MonoidAlgebra ℚ PrintedReflectionGroup ⧸
            (AddMonoidHom.mulLeft printedPrimitiveElement).ker)) := by
  obtain ⟨w₀, hgen, hann⟩ := printedSigmaModule_primitiveGenerator
  refine ⟨w₀, HodgeLean.Foundations.Library.AnnihilatorHom.bijective_mk_eval_of_annihilator
    (AddMonoidHom.mulLeft printedPrimitiveElement).ker printedPrimitiveElement
    (printedPrimitiveDenominator : ℚ) (Nat.cast_ne_zero.mpr printedPrimitiveDenominator_ne_zero)
    printedPrimitiveElement_mul_self (fun m ↦ ?_) w₀ hgen hann⟩
  rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft, smul_eq_mul]

end HodgeLean.Foundations.Program.G34Native.RationalSigmaGeneratorChecks

#print axioms HodgeLean.Foundations.Program.G34Native.printedPrimitiveElement_mul_self
#print axioms HodgeLean.Foundations.Program.G34Native.rationalSigmaModule_primitiveGenerator
#print axioms HodgeLean.Foundations.Program.G34Native.printedSigmaModule_rationalSigmaModule
#print axioms
  HodgeLean.Foundations.Program.G34Native.RationalSigmaGeneratorChecks.printedSigmaModule_bijective_mk_eval
#print axioms
  HodgeLean.Foundations.Program.G34Native.RationalSigmaGeneratorChecks.printedSigmaModule_moduleFinite
