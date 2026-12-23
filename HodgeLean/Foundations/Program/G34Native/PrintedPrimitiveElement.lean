module

public import HodgeLean.Foundations.Program.G34Native.PrintedPrimitiveProjector

@[expose] public section

/-!
# the primitive numerator as an element of `ℚ[G]`

PAPER: weil-qsqrt3-v1.5.tex §4, def:pt l.187-190 (`e` the rank-one projection of `ℚ[G]` onto a line
`Kv`, fixed by the Rosati involution) and the proof of lem:weiltype l.202 (`Hom_{K[G]}(V_σ, H_1)`
read as `e H_1`); §8.1, lem:gm l.466-473. The group-ring element `N = ∑_g N(g) g` of the printed
primitive coefficients, and `N² = d N` with `d = printedPrimitiveDenominator`.

Route: `printedPrimitiveCoefficient_square` holds in every integral action of `G`; at the left
regular action of `G` on `ℚ[G]` the integral action of the coefficients is left multiplication by
`N`, and evaluating at `1` gives `N * N = d • N`.

The inversion symmetry `N(g⁻¹) = N(g)` is `printedPrimitiveCoefficient_inverse`; it is applied, not
restated.
-/

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- **The printed primitive numerator in `ℚ[G]`**: `N = ∑_g N(g) g` with
`N(g) = printedPrimitiveCoefficient g`, `G` the printed reflection group.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §4, def:pt l.187-190 (the rank-one element `e` of
`ℚ[G]`; checked against source); Serre, *Linear Representations of Finite Groups*, GTM 42
(1977), §6.1 (the group algebra; citation not checked against the text). -/
def printedPrimitiveElement : MonoidAlgebra ℚ PrintedReflectionGroup :=
  ∑ g, (printedPrimitiveCoefficient g : ℚ) • MonoidAlgebra.of ℚ PrintedReflectionGroup g

namespace PrintedPrimitiveElement

/-- The left regular action of the printed group on `ℚ[G]`, by additive endomorphisms. -/
def leftRegular :
    PrintedReflectionGroup →* AddMonoid.End (MonoidAlgebra ℚ PrintedReflectionGroup) where
  toFun g := AddMonoidHom.mulLeft (MonoidAlgebra.of ℚ PrintedReflectionGroup g)
  map_one' := AddMonoidHom.ext fun x ↦
    show MonoidAlgebra.of ℚ PrintedReflectionGroup 1 * x = x by rw [map_one, one_mul]
  map_mul' g h := AddMonoidHom.ext fun x ↦
    show MonoidAlgebra.of ℚ PrintedReflectionGroup (g * h) * x =
        MonoidAlgebra.of ℚ PrintedReflectionGroup g *
          (MonoidAlgebra.of ℚ PrintedReflectionGroup h * x) by
      rw [map_mul, mul_assoc]

/-- The integral action of coefficients `a` at the left regular action is left multiplication by
`∑_g a(g) g`. -/
theorem integralAction_leftRegular (a : PrintedReflectionGroup → ℤ)
    (y : MonoidAlgebra ℚ PrintedReflectionGroup) :
    integralAction leftRegular a y =
      (∑ g, (a g : ℚ) • MonoidAlgebra.of ℚ PrintedReflectionGroup g) * y := by
  let ev : AddMonoid.End (MonoidAlgebra ℚ PrintedReflectionGroup) →+
      MonoidAlgebra ℚ PrintedReflectionGroup :=
    { toFun := fun f ↦ f y
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  rw [Finset.sum_mul]
  change ev (∑ g, a g • leftRegular g) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  change a g • (MonoidAlgebra.of ℚ PrintedReflectionGroup g * y) = _
  rw [smul_mul_assoc, Int.cast_smul_eq_zsmul]

end PrintedPrimitiveElement

/-- The coefficients of `printedPrimitiveElement` are the printed primitive coefficients.
Source: the definition `printedPrimitiveElement`. -/
theorem printedPrimitiveElement_coeff (g : PrintedReflectionGroup) :
    printedPrimitiveElement.coeff g = (printedPrimitiveCoefficient g : ℚ) := by
  classical
  simp [printedPrimitiveElement, MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- **Quasi-idempotence of the primitive numerator**: `N * N = d N` in `ℚ[G]`, with
`d = printedPrimitiveDenominator = 2 · printedCharacterDenominator · |G|`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §4, def:pt l.187-190 (`e` idempotent; checked against
source); Serre, *Linear Representations of Finite Groups*, GTM 42 (1977), §2.6, Thm. 8 (central
idempotents; citation not checked against the text); `printedPrimitiveCoefficient_square`. -/
theorem printedPrimitiveElement_mul_self :
    printedPrimitiveElement * printedPrimitiveElement =
      algebraMap ℚ _ (printedPrimitiveDenominator : ℚ) * printedPrimitiveElement := by
  have h := DFunLike.congr_fun
    (printedPrimitiveCoefficient_square PrintedPrimitiveElement.leftRegular) 1
  change integralAction PrintedPrimitiveElement.leftRegular printedPrimitiveCoefficient
      (integralAction PrintedPrimitiveElement.leftRegular printedPrimitiveCoefficient 1) =
    printedPrimitiveDenominator •
      integralAction PrintedPrimitiveElement.leftRegular printedPrimitiveCoefficient 1 at h
  rw [PrintedPrimitiveElement.integralAction_leftRegular,
    PrintedPrimitiveElement.integralAction_leftRegular, mul_one] at h
  change printedPrimitiveElement * printedPrimitiveElement =
    printedPrimitiveDenominator • printedPrimitiveElement at h
  rw [h, ← Nat.cast_smul_eq_nsmul ℚ, Algebra.smul_def]

end HodgeLean.Foundations.Program.G34Native
