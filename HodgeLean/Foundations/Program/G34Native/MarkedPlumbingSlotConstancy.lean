module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlotConstancyProofs

@[expose] public section

noncomputable section
open Set Topology HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

/-! Implication from the retained marking and printed root to the matrix values
on a dependently transported sheet and based loop tuple. The computation is
fibrewise. Joint continuity in a parametrized total cover is outside its scope. -/

open Set Topology in
/-- Transport the retained sheet and evaluate the printed matrices in chart slot order.
Source: G34 v1.5, Appendix A, `NielsenPeripheralCoverExport.RetainsData.monodromy`,
and `printedMonodromy_matrix`. -/
theorem retainedSlotMatrices {C : GaloisCurveCover PrintedReflectionGroup 20}
    {P : ∀ (b : Fin 20 → OnePoint ℂ) (y : ↥(Set.range b)ᶜ),
      (Fin 20 → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop}
    (d : NielsenPeripheralCoverExport.RetainsData C P)
    (hroot : C.root = printedMonodromy)
    (pair : Σ q : C.puncturedBase, Fin 20 → FundamentalGroup C.puncturedBase q)
    (hpair : (⟨d.y, d.gamma⟩ : Σ q : C.puncturedBase,
      Fin 20 → FundamentalGroup C.puncturedBase q) = pair) :
    ∃ u : C.puncturedMap ⁻¹' {pair.1}, ∀ j,
      printedMatrix ((C.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
        u (pair.2 j)).unop) = g34h_tuple skelg34_omega j.rev :=
  retainedSlotMatrices_aux d hroot pair hpair

private abbrev testExponent : Fin 17 → ℕ := markedRootPlumbingExponent

private theorem testPositive : ∀ j, 0 < testExponent j := by decide +kernel

local notation "r₀" => markedPlumbingSlitReference testExponent testPositive
local notation "D" t => markedPlumbingSelectedCover testExponent testPositive t
local notation "R₀" => markedPlumbingRetainedReference testExponent testPositive

private theorem testReferenceLabel (j : Fin 20) :
    ((D r₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
      (R₀).x ((R₀).gamma j)).unop = printedMonodromy j.rev := by
  have hroot : (D r₀).root = printedMonodromy :=
    (markedPrintedCover_marking (markedPlumbingSlitIndex testExponent testPositive r₀)).1
  exact (congrArg MulOpposite.unop ((R₀).monodromy j)).trans (congrFun hroot j.rev)

private theorem testMatrix15 :
    g34h_tuple skelg34_omega (15 : Fin 20).rev 1 2 = skelg34_omega := by
  change g34h_refl skelg34_omega 2 1 2 = skelg34_omega
  rw [g34h_refl, g34h_rootNorm_eq _ g34h_omega_sq_add, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  change (0 : ℂ) - (2 / 2) * (1 * (1 + (-1 - skelg34_omega))) = skelg34_omega
  ring

private theorem testMatrix16 : g34h_tuple skelg34_omega (16 : Fin 20).rev 1 2 = 0 := by
  change g34h_refl skelg34_omega 1 1 2 = 0
  rw [g34h_refl, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  change (0 : ℂ) - (2 / g34h_rootNorm skelg34_omega 1) * (0 * 0) = 0
  rw [zero_mul, mul_zero, sub_zero]

private theorem testOmegaNeZero : skelg34_omega ≠ 0 := by
  intro h
  have hquad := g34h_omega_sq_add
  rw [h] at hquad
  norm_num at hquad

-- Evaluate both sides in slot 15 and the shifted right side in slot 16.
set_option maxHeartbeats 400000 in
example :
    printedMatrix (((D r₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
      (R₀).x ((R₀).gamma 15)).unop) 1 2 = skelg34_omega ∧
    g34h_tuple skelg34_omega (15 : Fin 20).rev 1 2 = skelg34_omega ∧
    g34h_tuple skelg34_omega (16 : Fin 20).rev 1 2 = 0 ∧
    skelg34_omega ≠ 0 := by
  rw [testReferenceLabel, congrFun printedMonodromy_matrix]
  exact ⟨testMatrix15, testMatrix15, testMatrix16, testOmegaNeZero⟩

private def testHalf : ↥(Slit testExponent) := by
  refine ⟨fun _ ↦ ((1 / 2 : ℝ) : ℂ), ?_⟩
  change (fun j : Fin 17 ↦ (((1 / 2 : ℝ) : ℂ) ^ testExponent j)) ∈
      marked_plumbing_neighborhood ∧ ∀ j : Fin 17, 0 < (((1 / 2 : ℝ) : ℂ)).re
  constructor
  · apply Set.mem_iInter.mpr
    intro j
    change ‖(((1 / 2 : ℝ) : ℂ) ^ testExponent j)‖ < (1001 / 1000 : ℝ)
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hp : (1 / 2 : ℝ) ^ testExponent j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact hp.trans_lt (by norm_num)
  · intro j
    rw [Complex.ofReal_re]
    norm_num

-- Evaluate the labels at the all-half and all-ones parameters independently.
set_option maxHeartbeats 400000 in
example :
    let S := markedPlumbingSelectedRetained testExponent testPositive testHalf
    printedMatrix (((D testHalf).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
      S.x (S.gamma 15)).unop) 1 2 = skelg34_omega ∧
    printedMatrix (((D r₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
      (R₀).x ((R₀).gamma 15)).unop) 1 2 = skelg34_omega := by
  dsimp only
  rw [testReferenceLabel, congrFun printedMonodromy_matrix]
  refine ⟨?_, testMatrix15⟩
  let S := markedPlumbingSelectedRetained testExponent testPositive testHalf
  have hroot : (D testHalf).root = printedMonodromy :=
    (markedPrintedCover_marking (markedPlumbingSlitIndex testExponent testPositive testHalf)).1
  have hlabel := (congrArg MulOpposite.unop (S.monodromy 15)).trans
    (congrFun hroot (15 : Fin 20).rev)
  rw [hlabel, congrFun printedMonodromy_matrix]
  exact testMatrix15

set_option maxHeartbeats 400000 in
/-- Construct one conjugacy for the entire ordered peripheral tuple on each retained fibre.
Source: `marked_plumbing_retained_hconj`, `retainedSlotMatrices`, and
`marked_plumbing_retained_chart_basis`. -/
public theorem markedPlumbing_simultaneousConjugacy (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    MarkedPlumbingSimultaneousConjugacy e he :=
  marked_plumbing_retained_hconj e he fun t ↦
    let R := markedPlumbingRetainedReference e he
    let E := (markedPlumbingPositiveChart e he).move t
    retainedSlotMatrices (markedPlumbingSelectedRetained e he t)
      (markedPrintedCover_marking (markedPlumbingSlitIndex e he t)).1
      ⟨E R.y, fun j ↦ FundamentalGroup.map ⟨E, E.continuous⟩ R.y (R.gamma j)⟩
      (marked_plumbing_retained_chart_basis e he t)

-- The three-cycle relabels both slots and distinguishes the two conventions.
example :
    let relabel : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    (relabel ^ 3 = 1) ∧ relabel ≠ 1 ∧
      (relabel * a * relabel⁻¹) 1 = 2 ∧ (Equiv.swap (1 : Fin 3) 2) 1 = 2 ∧
      (relabel * b * relabel⁻¹) 2 = 0 ∧ (Equiv.swap (2 : Fin 3) 0) 2 = 0 ∧
      (relabel⁻¹ * a * relabel) 1 = 1 := by decide

end HodgeLean.Foundations.Program.G34Native
