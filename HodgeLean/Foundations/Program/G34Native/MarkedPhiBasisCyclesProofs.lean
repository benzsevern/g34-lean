module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiBasisCyclesDefs

@[expose] public section

noncomputable section

open HodgeLean.Papers HodgeLean.Foundations.Program
open scoped Matrix BigOperators

namespace HodgeLean.Foundations.Program.G34Native

local notation "Index" => (Fin 4 ⊕ Fin 4)

open MarkedPlumbingAtlasDefs (plumbingLeft plumbingRight)
open Matrix

-- A constant parameter tuple whose removal leaves a locally fixed residual.
private def intervalCoboundary (j : Fin 17) (i : Fin 4) : Fin 6 → ParabolicK :=
  match j.val, i.val with
  | 1, 0 => ![-2 - 2 * g34b_ω, 1 + g34b_ω, 2 * g34b_ω, -4 * g34b_ω, 2 * g34b_ω, 1 + g34b_ω]
  | 1, 1 => ![-2, 1, 2 + 2 * g34b_ω, -4 - 4 * g34b_ω, 2 + 2 * g34b_ω, 1]
  | 1, 2 => ![4/3 + 2/3 * g34b_ω, -2/3 - 1/3 * g34b_ω, -2/3 - 4/3 * g34b_ω,
      4/3 + 8/3 * g34b_ω, -2/3 - 4/3 * g34b_ω, -2/3 - 1/3 * g34b_ω]
  | 1, 3 => ![-4 - 2 * g34b_ω, 2 + g34b_ω, 2 + 4 * g34b_ω,
      -4 - 8 * g34b_ω, 2 + 4 * g34b_ω, 2 + g34b_ω]
  | 8, 0 => ![-2 - 2 * g34b_ω, 2, 2, -6 - 4 * g34b_ω, 2 + 6 * g34b_ω, 2]
  | 8, 1 => ![-2 - 2 * g34b_ω, 2, 2, -6 - 4 * g34b_ω, 2 + 6 * g34b_ω, 2]
  | 8, 2 => ![2/3 + 4/3 * g34b_ω, -4/3 - 2/3 * g34b_ω, -4/3 - 2/3 * g34b_ω,
      8/3 + 10/3 * g34b_ω, 2/3 - 8/3 * g34b_ω, -4/3 - 2/3 * g34b_ω]
  | 8, 3 => ![-2 - 2 * g34b_ω, 2, 2, -6 - 4 * g34b_ω, 2 + 6 * g34b_ω, 2]
  | 9, 0 => ![-3 - 3 * g34b_ω, 3, 3, -6 - 6 * g34b_ω, 3 + 6 * g34b_ω, 3]
  | 9, 1 => ![-3 - 2 * g34b_ω, 2 - g34b_ω, 2 - g34b_ω, -7 - 5 * g34b_ω, 3 + 5 * g34b_ω, 2 - g34b_ω]
  | 9, 2 => ![1 + 2 * g34b_ω, -2 - g34b_ω, -2 - g34b_ω, 2 + 4 * g34b_ω, -3 * g34b_ω, -2 - g34b_ω]
  | 9, 3 => ![-3 - 3 * g34b_ω, 3, 3, -6 - 6 * g34b_ω, 3 + 6 * g34b_ω, 3]
  | 10, 0 => ![-3 - 3 * g34b_ω, 3, 1 + 2 * g34b_ω, -4 - 8 * g34b_ω, 3 + 6 * g34b_ω, 3]
  | 10, 1 => ![-8/3 - 4/3 * g34b_ω, 4/3 - 4/3 * g34b_ω, 7/3 + 2/3 * g34b_ω,
      -20/3 - 16/3 * g34b_ω, 10/3 + 11/3 * g34b_ω, 4/3 - 4/3 * g34b_ω]
  | 10, 2 => ![4/3 + 5/3 * g34b_ω, -5/3 - 1/3 * g34b_ω, -8/3 - 7/3 * g34b_ω,
      7/3 + 11/3 * g34b_ω, -2/3 - 7/3 * g34b_ω, -5/3 - 1/3 * g34b_ω]
  | 10, 3 => ![-3 - 2 * g34b_ω, 2 - g34b_ω, 4 + 3 * g34b_ω,
      -6 - 8 * g34b_ω, 4 + 6 * g34b_ω, 2 - g34b_ω]
  | 11, 0 => ![-3 - 3 * g34b_ω, 3, -1 + 4 * g34b_ω, -2 - 10 * g34b_ω, 3 + 6 * g34b_ω, 3]
  | 11, 1 => ![-7/3 - 2/3 * g34b_ω, 2/3 - 5/3 * g34b_ω, 8/3 + 7/3 * g34b_ω,
      -22/3 - 20/3 * g34b_ω, 8/3 + 7/3 * g34b_ω, 2/3 - 5/3 * g34b_ω]
  | 11, 2 => ![5/3 + 4/3 * g34b_ω, -4/3 + 1/3 * g34b_ω, -10/3 - 11/3 * g34b_ω,
      8/3 + 10/3 * g34b_ω, -4/3 - 5/3 * g34b_ω, -4/3 + 1/3 * g34b_ω]
  | 11, 3 => ![-3 - g34b_ω, 1 - 2 * g34b_ω, 5 + 6 * g34b_ω,
      -6 - 10 * g34b_ω, 5 + 6 * g34b_ω, 1 - 2 * g34b_ω]
  | 12, 0 => ![-4 - 2 * g34b_ω, 2 + g34b_ω, 3 * g34b_ω, -2 - 7 * g34b_ω, 2 + 4 * g34b_ω, 2 + g34b_ω]
  | 12, 1 => ![-3, 1, 2 + 2 * g34b_ω, -5 - 5 * g34b_ω, 2 + 2 * g34b_ω, 1]
  | 12, 2 => ![1, -1, -2 - 2 * g34b_ω, 2 + 2 * g34b_ω, -1 - g34b_ω, -1]
  | 12, 3 => ![-4 - g34b_ω, 1, 3 + 4 * g34b_ω, -4 - 7 * g34b_ω, 3 + 4 * g34b_ω, 1]
  | 13, 0 => ![-2 - 2 * g34b_ω, 2, 2, -4 - 6 * g34b_ω, 2 * g34b_ω, 2]
  | 13, 1 => ![-8/3 - 4/3 * g34b_ω, 4/3 - 4/3 * g34b_ω, 4/3 - 4/3 * g34b_ω,
      -20/3 - 16/3 * g34b_ω, 4/3 + 8/3 * g34b_ω, 4/3 - 4/3 * g34b_ω]
  | 13, 2 => ![2/3 + 4/3 * g34b_ω, -4/3 - 2/3 * g34b_ω, -4/3 - 2/3 * g34b_ω,
      2/3 + 10/3 * g34b_ω, 2/3 - 2/3 * g34b_ω, -4/3 - 2/3 * g34b_ω]
  | 13, 3 => ![-2 - 2 * g34b_ω, 2, 2, -4 - 6 * g34b_ω, 2 * g34b_ω, 2]
  | 14, 1 => ![0, 0, 2, -2 - 2 * g34b_ω, 2 * g34b_ω, 0]
  | 14, 2 => ![0, 0, -2 - 2 * g34b_ω, 2 * g34b_ω, 2, 0]
  | 14, 3 => ![0, 0, 4 + 2 * g34b_ω, -2 - 4 * g34b_ω, -2 + 2 * g34b_ω, 0]
  | 15, 0 => ![0, 0, -1 + g34b_ω, -3 * g34b_ω, 1 + 2 * g34b_ω, 0]
  | 15, 1 => ![0, 0, 2 + g34b_ω, -3 - 3 * g34b_ω, 1 + 2 * g34b_ω, 0]
  | 15, 2 => ![0, 0, -2 - 2 * g34b_ω, 1 + 2 * g34b_ω, 1, 0]
  | 15, 3 => ![0, 0, 3 + 3 * g34b_ω, -3 - 6 * g34b_ω, 3 * g34b_ω, 0]
  | 16, 0 => ![0, 0, 0, -2 - 4 * g34b_ω, 2 + 4 * g34b_ω, 0]
  | 16, 1 => ![0, 0, 0, -2 - 2 * g34b_ω, 2 + 2 * g34b_ω, 0]
  | 16, 3 => ![0, 0, 0, -2 - 4 * g34b_ω, 2 + 4 * g34b_ω, 0]
  | _, _ => 0

private def intervalLift (j : Fin 17) (i : Index) : pc_Z printedParabolicTuple :=
  Sum.elim (fun _ ↦ 0)
    (fun t ↦ ∑ k : Fin 4, g34b_X j k t •
      (⟨_, printedParabolicParameters_mem (Sum.inl k)⟩ : pc_Z printedParabolicTuple)) i

private theorem intervalLift_class (j : Fin 17) (i : Index) :
    (Submodule.mkQ _ : pc_Z printedParabolicTuple →ₗ[ParabolicK]
      pc_Vpar printedParabolicTuple) (intervalLift j i) =
    Sum.elim (fun _ ↦ 0)
      (fun t ↦ ∑ k : Fin 4, g34b_X j k t • printedParabolicBasis (Sum.inl k)) i := by
  cases i with
  | inl k => exact map_zero _
  | inr k =>
    change (Submodule.mkQ _) (∑ t : Fin 4, g34b_X j t k •
      (⟨_, printedParabolicParameters_mem (Sum.inl t)⟩ : pc_Z printedParabolicTuple)) = _
    simp only [map_sum, map_smul, Sum.elim_inr, printedParabolicBasis_apply,
      printedParabolicCocycle, Submodule.mkQ_apply]

private def intervalLeft (j : Fin 17) : Fin 20 := Fin.ofNat 20 (plumbingLeft j - 1)
private def intervalRight (j : Fin 17) : Fin 20 := Fin.ofNat 20 (plumbingRight j - 1)

private def returnProduct (j : Fin 17) : Matrix (Fin 6) (Fin 6) ParabolicK :=
  if j = 2 then printedParabolicTuple 1
  else if j = 4 then printedParabolicTuple 3 else printedParabolicTuple 16

private theorem reflection_pair_mul (k : Fin 10)
    (A : Matrix (Fin 6) (Fin 6) ParabolicK) :
    g34h_refl g34b_ω k * (g34h_refl g34b_ω k * A) = A := by
  rw [← mul_assoc, printedParabolicReflection_square, one_mul]

private theorem intervalProduct_periodTwo (j : Fin 17)
    (hj : ¬ markedRootPlumbingHurwitzPeriod j = 1) :
    (((List.finRange 20).filter (fun t ↦ intervalLeft j ≤ t ∧
      t ≤ intervalRight j)).map printedParabolicTuple).prod = returnProduct j := by
  have h : j = 2 ∨ j = 4 ∨ j = 11 := by
    by_contra hn
    apply hj
    rw [markedRootPlumbingHurwitzPeriod, ite_eq_right hn]
  rcases h with h | h | h <;> subst j
  · change g34h_refl g34b_ω 0
      * (g34h_refl g34b_ω 1 * (g34h_refl g34b_ω 1
      * (g34h_refl g34b_ω 2 * (g34h_refl g34b_ω 2
      * (g34h_refl g34b_ω 3 * (g34h_refl g34b_ω 3 * 1)))))) = g34h_refl g34b_ω 0
    simp only [mul_one, printedParabolicReflection_square]
  · change g34h_refl g34b_ω 1
      * (g34h_refl g34b_ω 2 * (g34h_refl g34b_ω 2
      * (g34h_refl g34b_ω 3 * (g34h_refl g34b_ω 3 * 1)))) = g34h_refl g34b_ω 1
    simp only [mul_one, printedParabolicReflection_square]
  · change g34h_refl g34b_ω 4 * (g34h_refl g34b_ω 4
      * (g34h_refl g34b_ω 5 * (g34h_refl g34b_ω 5
      * (g34h_refl g34b_ω 6 * (g34h_refl g34b_ω 6
      * (g34h_refl g34b_ω 7 * (g34h_refl g34b_ω 7 * (g34h_refl g34b_ω 8 * 1)))))))) = g34h_refl g34b_ω 8
    simp only [reflection_pair_mul, mul_one]

private def intervalReturnVector (j : Fin 17) (i : Index) : Fin 6 → ParabolicK :=
  let l := intervalLeft j
  let r := intervalRight j
  let transport := if l.val % 2 = 0 then 1 else printedParabolicTuple l
  let value := transport *ᵥ ∑ s ∈ Finset.univ.filter (fun s : Fin 20 ↦ l ≤ s ∧ s ≤ r),
    parabolicSignedValues (printedParabolicLambda i) s
  if markedRootPlumbingHurwitzPeriod j = 1 then value else value + returnProduct j *ᵥ value

-- Coordinates of the returning word, checked once per interval and basis vector.
private def intervalReturnCoordinates (j : Fin 17) (i : Fin 4) : Fin 6 → ParabolicK :=
  match j.val, i.val with
  | 0, 0 => ![1, -1 - g34b_ω, 1, g34b_ω, -1 - g34b_ω, g34b_ω]
  | 0, 1 => ![1, 0, 0, 1 + g34b_ω, 0, 0]
  | 0, 2 => ![0, 1, 1 + g34b_ω, 0, 0, 0]
  | 0, 3 => ![1, g34b_ω, -1 - g34b_ω, g34b_ω, -1 - g34b_ω, 1]
  | 1, 0 => ![0, -1 + g34b_ω, 0, 0, 0, 1 - g34b_ω]
  | 1, 1 => ![0, 1 + 2 * g34b_ω, 0, 0, 0, -1 - 2 * g34b_ω]
  | 1, 2 => ![0, -g34b_ω, 0, 0, 0, g34b_ω]
  | 1, 3 => ![0, 3 * g34b_ω, 0, 0, 0, -3 * g34b_ω]
  | 2, 1 => ![5/3 + 1/3 * g34b_ω, 2/3 + 1/3 * g34b_ω, -1/3 + 1/3 * g34b_ω,
      5/3 + 4/3 * g34b_ω, 2/3 + 1/3 * g34b_ω, -1/3 - 2/3 * g34b_ω]
  | 2, 2 => ![-1/3 - 2/3 * g34b_ω, 5/3 + 1/3 * g34b_ω, 5/3 + 4/3 * g34b_ω,
      2/3 + 1/3 * g34b_ω, -1/3 + 1/3 * g34b_ω, 2/3 + 1/3 * g34b_ω]
  | 2, 3 => ![2 + g34b_ω, 1 + 2 * g34b_ω, -2 - g34b_ω, -1 + g34b_ω, -1 - 2 * g34b_ω, 1 - g34b_ω]
  | 3, 1 => ![1, 0, 0, 1 + g34b_ω, 0, 0]
  | 3, 2 => ![0, 1, 1 + g34b_ω, 0, 0, 0]
  | 3, 3 => ![1, g34b_ω, -1 - g34b_ω, g34b_ω, -1 - g34b_ω, 1]
  | 4, 2 => ![0, 2, 2 + 2 * g34b_ω, 0, 0, 0]
  | 4, 3 => ![-g34b_ω, 2 * g34b_ω, -2 - 2 * g34b_ω, -1, -2 - 2 * g34b_ω, 2]
  | 5, 2 => ![0, 1, 1 + g34b_ω, 0, 0, 0]
  | 6, 2 => ![0, 1, 1 + g34b_ω, 0, 0, 0]
  | 6, 3 => ![1, g34b_ω, -1 - g34b_ω, g34b_ω, -1 - g34b_ω, 1]
  | 7, 3 => ![1, g34b_ω, -1 - g34b_ω, g34b_ω, -1 - g34b_ω, 1]
  | 8, 0 => ![-1 - g34b_ω, g34b_ω, g34b_ω, g34b_ω, g34b_ω, 1]
  | 8, 1 => ![-1 - g34b_ω, g34b_ω, g34b_ω, g34b_ω, g34b_ω, 1]
  | 8, 2 => ![1/3 + 2/3 * g34b_ω, 1/3 - 1/3 * g34b_ω, 1/3 - 1/3 * g34b_ω,
      1/3 - 1/3 * g34b_ω, 1/3 - 1/3 * g34b_ω, -2/3 - 1/3 * g34b_ω]
  | 8, 3 => ![-1 - g34b_ω, g34b_ω, g34b_ω, g34b_ω, g34b_ω, 1]
  | 9, 0 => ![-2 - g34b_ω, 1 + 2 * g34b_ω, 0, 0, 0, 1 - g34b_ω]
  | 9, 1 => ![-5/3 - 1/3 * g34b_ω, 4/3 + 5/3 * g34b_ω, -2/3 - 1/3 * g34b_ω,
      -2/3 - 1/3 * g34b_ω, -2/3 - 1/3 * g34b_ω, 1/3 - 4/3 * g34b_ω]
  | 9, 2 => ![1 + g34b_ω, -g34b_ω, 0, 0, 0, -1]
  | 9, 3 => ![-2 - g34b_ω, 1 + 2 * g34b_ω, 0, 0, 0, 1 - g34b_ω]
  | 10, 0 => ![-1, 2 * g34b_ω, -1, -g34b_ω, 1 + g34b_ω, 1 - 2 * g34b_ω]
  | 10, 1 => ![-1, 1 + 2 * g34b_ω, 0, -1 - g34b_ω, 0, -1 - 2 * g34b_ω]
  | 10, 2 => ![1 + g34b_ω, -g34b_ω, -1 - g34b_ω, 0, 0, g34b_ω]
  | 10, 3 => ![-1, 2 * g34b_ω, 1 + g34b_ω, -g34b_ω, 1 + g34b_ω, -1 - 3 * g34b_ω]
  | 11, 0 => ![1, g34b_ω, -2, -2 * g34b_ω, 2 + 2 * g34b_ω, 2 - 4 * g34b_ω]
  | 11, 1 => ![-g34b_ω, 1 + g34b_ω, 0, -2 - 2 * g34b_ω, 0, -2 - 4 * g34b_ω]
  | 11, 2 => ![g34b_ω, -1 - g34b_ω, -2 - 2 * g34b_ω, 0, 0, 2 * g34b_ω]
  | 11, 3 => ![1, g34b_ω, 2 + 2 * g34b_ω, -2 * g34b_ω, 2 + 2 * g34b_ω, -2 - 6 * g34b_ω]
  | 12, 0 => ![-1, 2 * g34b_ω, -1, -g34b_ω, 1 + g34b_ω, 1 - 2 * g34b_ω]
  | 12, 1 => ![-1, 1 + 2 * g34b_ω, 0, -1 - g34b_ω, 0, -1 - 2 * g34b_ω]
  | 12, 2 => ![0, -1 - g34b_ω, -1 - g34b_ω, 0, 0, g34b_ω]
  | 12, 3 => ![-1, 2 * g34b_ω, 1 + g34b_ω, -g34b_ω, 1 + g34b_ω, -1 - 3 * g34b_ω]
  | 13, 0 => ![-1, 1 + g34b_ω, -g34b_ω, -g34b_ω, -g34b_ω, -g34b_ω]
  | 13, 1 => ![-2/3 + 2/3 * g34b_ω, 4/3 + 2/3 * g34b_ω, -2/3 - 4/3 * g34b_ω,
      -2/3 - 4/3 * g34b_ω, -2/3 - 4/3 * g34b_ω, -2/3 - 4/3 * g34b_ω]
  | 13, 2 => ![2/3 + 1/3 * g34b_ω, -1/3 - 2/3 * g34b_ω, -1/3 + 1/3 * g34b_ω,
      -1/3 + 1/3 * g34b_ω, -1/3 + 1/3 * g34b_ω, -1/3 + 1/3 * g34b_ω]
  | 13, 3 => ![-1, 1 + g34b_ω, -g34b_ω, -g34b_ω, -g34b_ω, -g34b_ω]
  | 14, 1 => ![0, 0, 1, 0, 0, -1]
  | 14, 2 => ![0, 0, -1 - g34b_ω, 0, 0, 1 + g34b_ω]
  | 14, 3 => ![0, 0, 2 + g34b_ω, 0, 0, -2 - g34b_ω]
  | 15, 0 => ![1 + g34b_ω, -1, -1, -g34b_ω, 1 + g34b_ω, -g34b_ω]
  | 15, 1 => ![2/3 + 1/3 * g34b_ω, -1/3 + 1/3 * g34b_ω, 2/3 + 1/3 * g34b_ω,
      -1/3 - 2/3 * g34b_ω, 2/3 + 1/3 * g34b_ω, -4/3 - 2/3 * g34b_ω]
  | 15, 2 => ![0, 0, -1 - g34b_ω, 0, 0, 1 + g34b_ω]
  | 15, 3 => ![1 + g34b_ω, -1, 1 + g34b_ω, -g34b_ω, 1 + g34b_ω, -2 - 2 * g34b_ω]
  | 16, 0 => ![1 + g34b_ω, -1, -1, -g34b_ω, 1 + g34b_ω, -g34b_ω]
  | 16, 1 => ![2/3 + 1/3 * g34b_ω, -1/3 + 1/3 * g34b_ω, -1/3 + 1/3 * g34b_ω,
      -1/3 - 2/3 * g34b_ω, 2/3 + 1/3 * g34b_ω, -1/3 - 2/3 * g34b_ω]
  | 16, 3 => ![1 + g34b_ω, -1, -1, -g34b_ω, 1 + g34b_ω, -g34b_ω]
  | _, _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem intervalReturnVector_eq (j : Fin 17) :
    ∀ i : Index, intervalReturnVector j i = Sum.elim (fun _ ↦ 0)
      (intervalReturnCoordinates j) i := by
  fin_cases j <;> decide +kernel

private def intervalValue (j : Fin 17) (i : Index) (t : Fin 20) : Fin 6 → ParabolicK :=
  if intervalLeft j ≤ t ∧ t ≤ intervalRight j then
    Sum.elim (fun _ ↦ 0) (intervalReturnCoordinates j) i
  else 0

private theorem intervalIncrement_eq (j : Fin 17) (i : Index) (t : Fin 20) :
    printedIntervalCycleParameterIncrement j i t = intervalValue j i t := by
  unfold intervalValue
  rw [← intervalReturnVector_eq j i]
  let l := intervalLeft j
  let r := intervalRight j
  let word : Fin 6 → ParabolicK :=
    ∑ s ∈ Finset.univ.filter (fun s : Fin 20 ↦ l ≤ s ∧ s ≤ r),
      parabolicSignedValues (printedParabolicLambda i) s
  let product := (((List.finRange 20).filter (fun s ↦ l ≤ s ∧ s ≤ r)).map
    printedParabolicTuple).prod
  let value := pc_Q printedParabolicTuple l *ᵥ word
  let shortValue := (if l.val % 2 = 0 then 1 else printedParabolicTuple l) *ᵥ word
  change (if l ≤ t ∧ t ≤ r then
    (if markedRootPlumbingHurwitzPeriod j = 1 then value else value + product *ᵥ value)
    else 0) = (if l ≤ t ∧ t ≤ r then
    (if markedRootPlumbingHurwitzPeriod j = 1 then shortValue
      else shortValue + returnProduct j *ᵥ shortValue) else 0)
  have hvalue : value = shortValue :=
    congrArg (fun M ↦ M *ᵥ word) (printedParabolicTuple_prefix l)
  rw [hvalue]
  by_cases hp : markedRootPlumbingHurwitzPeriod j = 1
  · simp only [ite_eq_left hp]
  · have hprod : product = returnProduct j := intervalProduct_periodTwo j hp
    rw [hprod]

private def intervalCoefficient (j : Fin 17) (i : Index) (t : Fin 20) : ParabolicK :=
  Sum.elim (fun _ ↦ 0)
    (fun a ↦ (∑ k : Fin 4, g34b_X j k a * printedParabolicLambda (Sum.inl k) t) / 2) i

private theorem intervalLift_apply (j : Fin 17) (i : Index) (t : Fin 20) :
    (intervalLift j i).val t = intervalCoefficient j i t • parabolicRootAt t := by
  cases i with
  | inl k => exact (zero_smul ParabolicK _).symm
  | inr a =>
    change ((pc_Z printedParabolicTuple).subtype (∑ k : Fin 4, g34b_X j k a •
      (⟨_, printedParabolicParameters_mem (Sum.inl k)⟩ : pc_Z printedParabolicTuple))) t = _
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Submodule.subtype_apply, Pi.smul_apply,
      parabolicParameters, Sum.elim_inr, intervalCoefficient,
      Finset.sum_div, Finset.sum_smul, smul_smul, mul_div_assoc]

private def conjugateRoot (t : Fin 20) : Fin 6 → ParabolicK :=
  g34h_root (-1 - g34b_ω) ⟨t.val / 2, by omega⟩

private theorem fixed_of_root_pairing (t : Fin 20) (v : Fin 6 → ParabolicK)
    (h : conjugateRoot t ⬝ᵥ v = 0) :
    (printedParabolicTuple t - 1) *ᵥ v = 0 := by
  change ((1 - (2 / g34h_rootNorm g34b_ω _) •
    Matrix.vecMulVec (parabolicRootAt t) (conjugateRoot t)) - 1) *ᵥ v = 0
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, h, MulOpposite.op_zero, zero_smul, smul_zero, sub_zero, sub_self]

private def intervalResidualEquation (j : Fin 17) (i : Fin 4) (t : Fin 20) : Prop :=
  conjugateRoot t ⬝ᵥ (intervalValue j (Sum.inr i) t -
    intervalCoefficient j (Sum.inr i) t • parabolicRootAt t -
    intervalCoboundary j i) = 0

private instance (j : Fin 17) (i : Fin 4) (t : Fin 20) :
    Decidable (intervalResidualEquation j i t) :=
  inferInstanceAs (Decidable (_ = (0 : ParabolicK)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem intervalResidualRight (j : Fin 17) (i : Fin 4) :
    ∀ t : Fin 20, intervalResidualEquation j i t := by
  fin_cases j <;> fin_cases i <;> (as_aux_lemma => decide +kernel)

private theorem intervalResidual (j : Fin 17) (i : Index) (t : Fin 20) :
    conjugateRoot t ⬝ᵥ (intervalValue j i t -
      intervalCoefficient j i t • parabolicRootAt t -
      Sum.elim (fun _ ↦ 0) (intervalCoboundary j) i) = 0 := by
  cases i with
  | inl i =>
    have hv : intervalValue j (Sum.inl i) t = 0 := by
      simp only [intervalValue, Sum.elim_inl, ite_self]
    rw [hv]
    change conjugateRoot t ⬝ᵥ (0 - (0 : ParabolicK) • parabolicRootAt t - 0) = 0
    simp only [zero_smul, sub_zero, dotProduct_zero]
  | inr i => exact intervalResidualRight j i t

set_option maxHeartbeats 400000 in
theorem printed_interval_cycle_displacement_aux
    (j : Fin 17) (i : Index) :
    ∃ h : printedIntervalCycleParameterIncrement j i ∈ pc_Z printedParabolicTuple,
      (Submodule.Quotient.mk ⟨printedIntervalCycleParameterIncrement j i, h⟩ :
        pc_Vpar printedParabolicTuple) =
        Sum.elim (fun _ ↦ 0)
          (fun t ↦ ∑ k : Fin 4, g34b_X j k t • printedParabolicBasis (Sum.inl k)) i := by
  let a := printedIntervalCycleParameterIncrement j i
  let b := intervalLift j i
  let v := Sum.elim (fun _ ↦ 0) (intervalCoboundary j) i
  have hlocal : a - b.val - (fun _ ↦ v) ∈ pc_localPart printedParabolicTuple := by
    refine Submodule.mem_pi.mpr fun t _ ↦ LinearMap.mem_ker.mpr ?_
    apply fixed_of_root_pairing
    change conjugateRoot t ⬝ᵥ (printedIntervalCycleParameterIncrement j i t -
      (intervalLift j i).val t - v) = 0
    rw [intervalIncrement_eq, intervalLift_apply]
    exact intervalResidual j i t
  have hcob : (fun _ : Fin 20 ↦ v) ∈ pc_coboundaries (K := ParabolicK) (Fin 6) 20 :=
    ⟨v, rfl⟩
  have htrivial : a - b.val ∈ pc_trivialPart printedParabolicTuple := by
    have hlocal' : a - b.val - (fun _ ↦ v) ∈ pc_trivialPart printedParabolicTuple :=
      (show pc_localPart printedParabolicTuple ≤ _ from le_sup_right) hlocal
    have hcob' : (fun _ : Fin 20 ↦ v) ∈ pc_trivialPart printedParabolicTuple :=
      (show pc_coboundaries (K := ParabolicK) (Fin 6) 20 ≤ _ from le_sup_left) hcob
    have hsum := (pc_trivialPart printedParabolicTuple).add_mem hlocal' hcob'
    simpa only [sub_add_cancel] using hsum
  have hdiff := pc_trivialPart_le_Z printedParabolicTuple printedParabolicTuple_product htrivial
  have ha : a ∈ pc_Z printedParabolicTuple := by
    simpa only [sub_add_cancel] using (pc_Z printedParabolicTuple).add_mem hdiff b.property
  refine ⟨ha, ?_⟩
  rw [← intervalLift_class, Submodule.mkQ_apply]
  exact (Submodule.Quotient.eq _).mpr htrivial

#print axioms printed_interval_cycle_displacement_aux

end HodgeLean.Foundations.Program.G34Native
