module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicCommutant
public import HodgeLean.Foundations.Program.PrymParabolicSaturatedSchur

@[expose] public section

/-! # The reflection coordinate cup matrix and its exact dimension factor -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix
namespace HodgeLean.Foundations.Program.G34Native

/-- Transposed unitarity in the coefficient convention used by coordinate cup matrices.
Source: G34 v1.5, Appendix A; `printedParabolicRepresentation_unitary`. -/
theorem printedParabolic_transpose_conj (h : PrintedReflectionGroup) :
    (printedParabolicRepresentation h)ᵀ * (printedParabolicRepresentation h).map star = 1 := by
  have hu := printedParabolicRepresentation_unitary h
  simp only [Matrix.mul_one] at hu
  have h' := congrArg Matrix.transpose hu
  rw [Matrix.transpose_mul, Matrix.transpose_one] at h'
  rw [← h']
  rfl

/-- The coordinate cup matrix of two equivariant reflection cochains is scalar, with
scalar one sixth of the full cup form. This holds for every puncture count and tuple.
Source: Serre, Linear Representations of Finite Groups, §2.2;
G34 v1.5, Proposition 7.1, Step 3; Hatcher, Algebraic Topology, §3.2. -/
theorem printedCoordinateCup_schur {r : ℕ} (g : Fin r → PrintedReflectionGroup)
    (α β : hg_Edge PrintedReflectionGroup r → Fin 6 → ParabolicK)
    (hα : α ∈ hg_eqCochain1 printedParabolicRepresentation)
    (hβ : β ∈ hg_eqCochain1 printedParabolicRepresentation) (i j : Fin 6) :
    hg6_coordCup g i j α β =
      if i = j then (6 : ParabolicK)⁻¹ * hg4_cupForm g 1 α β else 0 := by
  set M := Matrix.of (fun i j => hg6_coordCup g i j α β) with hMdef
  have hcomm : ∀ h : PrintedReflectionGroup,
      M * (printedParabolicRepresentation h).map star =
        (printedParabolicRepresentation h).map star * M := by
    intro h
    have hM := hg6_coordMat_equivariant printedParabolicRepresentation g α β hα hβ h
    rw [← hMdef] at hM
    nth_rewrite 1 [hM]
    rw [Matrix.mul_assoc, printedParabolic_transpose_conj, Matrix.mul_one]
  have hs := printedParabolic_commutant_conj M hcomm
  have hentry : ∀ a b, hg6_coordCup g a b α β = if a = b then M 0 0 else 0 := by
    intro a b
    have h := congrFun (congrFun hs a) b
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    exact h
  have htr := hg6_coordCup_trace g α β
  simp only [hentry, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at htr
  have h6 : (6 : ParabolicK) ≠ 0 := by norm_num
  rw [hentry]
  split_ifs
  · rw [← htr]
    field_simp
    norm_num
  · rfl

/-- The full reflection cup form is exactly six times a retained diagonal coordinate.
Source: G34 v1.5, Proposition 7.1, Step 3; `printedCoordinateCup_schur`. -/
theorem printedCoordinateCup_dimension_factor {r : ℕ} (g : Fin r → PrintedReflectionGroup)
    (α β : hg_Edge PrintedReflectionGroup r → Fin 6 → ParabolicK)
    (hα : α ∈ hg_eqCochain1 printedParabolicRepresentation)
    (hβ : β ∈ hg_eqCochain1 printedParabolicRepresentation) (i : Fin 6) :
    hg4_cupForm g 1 α β = 6 * hg6_coordCup g i i α β := by
  rw [printedCoordinateCup_schur g α β hα hβ i i]
  simp only [ite_true]
  have h6 : (6 : ParabolicK) ≠ 0 := by norm_num
  rw [← mul_assoc, mul_inv_cancel₀ h6, one_mul]

#print axioms printedParabolic_transpose_conj
#print axioms printedCoordinateCup_schur
#print axioms printedCoordinateCup_dimension_factor
end HodgeLean.Foundations.Program.G34Native
