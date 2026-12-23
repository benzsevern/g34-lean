module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometryDefs

/-! The signed interval cocycle change before passage to parabolic coordinates. -/

@[expose] public section

open HodgeLean.Papers HodgeLean.Foundations.Program
open scoped Matrix BigOperators

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry

/-- The signed increment read in the local cocycle values.
Source: G34 v1.5, Lemma 7.2 and Appendix A; `meridianParameters` and `pc_c`. -/
def signedIntervalCocycleColumn (j : Fin 17) (i : Fin 4 ⊕ Fin 4) :
    Fin 20 → Fin 6 → ParabolicK :=
  pc_c printedParabolicTuple
    (meridianParameters j i - parabolicParameters (printedParabolicLambda i))

private theorem intervalProduct :
    ([1, 2, 3, 4, 5, 6, 7].map printedParabolicTuple).prod = printedParabolicTuple 1 := by
  change g34h_refl g34b_ω 0 *
    (g34h_refl g34b_ω 1 * (g34h_refl g34b_ω 1 *
    (g34h_refl g34b_ω 2 * (g34h_refl g34b_ω 2 *
    (g34h_refl g34b_ω 3 * (g34h_refl g34b_ω 3 * 1)))))) = g34h_refl g34b_ω 0
  rw [mul_one, printedParabolicReflection_square, mul_one,
    printedParabolicReflection_square, mul_one, printedParabolicReflection_square, mul_one]

private theorem intervalValue :
    (∑ t ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 20)),
      parabolicSignedValues (printedParabolicLambda (Sum.inr 1)) t) =
      parabolicRootAt 2 := by
  have h₂ : parabolicSignedValues (printedParabolicLambda (Sum.inr 1)) 2 =
      parabolicRootAt 2 := by
    change (1 : ParabolicK) • parabolicRootAt 2 = _
    exact one_smul _ _
  have hz (t : Fin 20) (ht : t ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 20))) (hne : t ≠ 2) :
      parabolicSignedValues (printedParabolicLambda (Sum.inr 1)) t = 0 := by
    fin_cases t <;>
      first
      | contradiction
      | exact (zero_smul ParabolicK _)
      | exfalso; revert ht; decide
  rw [← h₂]
  exact Finset.sum_eq_single 2 (fun t ht hne ↦ hz t ht hne) (fun h ↦ (h (by decide)).elim)

private theorem increment :
    printedIntervalCycleParameterIncrement 2 (Sum.inr 1) 2 =
      printedParabolicTuple 1 *ᵥ parabolicRootAt 2 + parabolicRootAt 2 := by
  have hlist : ((List.finRange 20).filter (fun t ↦ (1 : Fin 20) ≤ t ∧ t ≤ 7)) =
      [1, 2, 3, 4, 5, 6, 7] := by decide
  have hset : Finset.univ.filter (fun t : Fin 20 ↦ 1 ≤ t ∧ t ≤ 7) =
      {1, 2, 3, 4, 5, 6, 7} := by decide
  let value := pc_Q printedParabolicTuple 1 *ᵥ
    (∑ t ∈ Finset.univ.filter (fun t : Fin 20 ↦ 1 ≤ t ∧ t ≤ 7),
      parabolicSignedValues (printedParabolicLambda (Sum.inr 1)) t)
  let prod := (((List.finRange 20).filter (fun t ↦ (1 : Fin 20) ≤ t ∧ t ≤ 7)).map
    printedParabolicTuple).prod
  change (if (1 : Fin 20) ≤ 2 ∧ (2 : Fin 20) ≤ 7 then
    (if markedRootPlumbingHurwitzPeriod 2 = 1 then value else value + prod *ᵥ value) else 0) = _
  rw [if_pos (by decide), if_neg (by decide)]
  dsimp only [value, prod]
  rw [hlist, hset, intervalProduct, intervalValue]
  have hp : pc_Q printedParabolicTuple (1 : Fin 20) = printedParabolicTuple 1 := by
    rw [printedParabolicTuple_prefix]
    rfl
  rw [hp]
  change _ + printedParabolicTuple 1 *ᵥ (printedParabolicTuple 1 *ᵥ parabolicRootAt 2) = _
  rw [Matrix.mulVec_mulVec]
  change _ + (g34h_refl g34b_ω 0 * g34h_refl g34b_ω 0) *ᵥ parabolicRootAt 2 = _
  rw [printedParabolicReflection_square, Matrix.one_mulVec]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
/-- One nonzero entry of the signed period-two cocycle change agrees with the printed block.
Source: G34 v1.5, Appendix A, the interval, basis and matrix tables;
`printedIntervalCycleParameterIncrement`, `meridianParameters` and `g34b_N`. -/
private theorem signedColumn :
    (signedIntervalCocycleColumn 2 (Sum.inr 1) 2 0).re = -18 ∧
    ((-(markedRootPlumbingCenterOrder : ParabolicK)) *
      g34b_N 2 (Sum.inl 1) (Sum.inr 1)).re = -18 := by
  unfold signedIntervalCocycleColumn meridianParameters
  rw [sub_sub_cancel_left]
  constructor
  · unfold pc_c HodgeLean.Foundations.Library.ParabolicCohomology.loopValue
    change (((1 - printedParabolicTuple 2) *ᵥ
      (-((markedRootPlumbingCenterOrder : ParabolicK) •
        printedIntervalCycleParameterIncrement 2 (Sum.inr 1) 2))) 0).re = -18
    rw [increment]
    decide +kernel
  · decide +kernel

example : (signedIntervalCocycleColumn 2 (Sum.inr 1) 2 0).re = -18 :=
  signedColumn.1

#print axioms signedIntervalCocycleColumn
#print axioms intervalProduct
#print axioms intervalValue
#print axioms increment
#print axioms signedColumn

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry
