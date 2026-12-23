module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitArithmetic

@[expose] public section

/-! # Six separating vectors in the integer orbit table -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
noncomputable section
open HodgeLean.Papers
open scoped QuadraticAlgebra
namespace HodgeLean.Foundations.Program.G34Native

/-- The complex vectors with the table's fixed integral scale.
Source: G34 v1.5, Appendix A; `reflectionOrbitBlocks`. -/
def reflectionOrbitVector (j : Fin 756) : Fin 6 → ℂ :=
  fun k ↦ reflectionEvaluation ((reflectionOrbitEntry j.val) k)

/-- Six stored vectors distinguish arbitrary six-dimensional matrices.
Source: the explicit vectors in `reflectionOrbitBlocks`; linear algebra. -/
theorem reflectionOrbitVector_separates (M N : Matrix (Fin 6) (Fin 6) ℂ)
    (h : ∀ j, M.mulVec (reflectionOrbitVector j) = N.mulVec (reflectionOrbitVector j)) :
    M = N := by
  have h0 := h 0
  have h2 := h 2
  have h7 := h 7
  have h17 := h 17
  have h306 := h 306
  have h374 := h 374
  have v0 : reflectionOrbitVector 0 = ![0, 0, 3, 0, 0, -3] := by
    change (fun k ↦ reflectionEvaluation ((![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-3, 0⟩] : Fin 6 → ReflectionInteger) k)) = _
    funext k
    fin_cases k <;> norm_num [reflectionEvaluation_apply]
  have v2 : reflectionOrbitVector 2 = ![0, 3 * skelg34_omega, 0, 0, 0, -3] := by
    change (fun k ↦ reflectionEvaluation ((![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-3, 0⟩] : Fin 6 → ReflectionInteger) k)) = _
    funext k
    fin_cases k <;> norm_num [reflectionEvaluation_apply]
  have v7 : reflectionOrbitVector 7 = ![0, -3, 3, 0, 0, 0] := by
    change (fun k ↦ reflectionEvaluation ((![⟨0, 0⟩, ⟨-3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] : Fin 6 → ReflectionInteger) k)) = _
    funext k
    fin_cases k <;> norm_num [reflectionEvaluation_apply]
  have v17 : reflectionOrbitVector 17 = ![3, 0, 0, 0, 0, -3] := by
    change (fun k ↦ reflectionEvaluation ((![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-3, 0⟩] : Fin 6 → ReflectionInteger) k)) = _
    funext k
    fin_cases k <;> norm_num [reflectionEvaluation_apply]
  have v306 : reflectionOrbitVector 306 = ![0, 0, 0, 3, 0, -3] := by
    change (fun k ↦ reflectionEvaluation ((![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨-3, 0⟩] : Fin 6 → ReflectionInteger) k)) = _
    funext k
    fin_cases k <;> norm_num [reflectionEvaluation_apply]
  have v374 : reflectionOrbitVector 374 = ![3, 0, 0, 0, -3, 0] := by
    change (fun k ↦ reflectionEvaluation ((![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-3, 0⟩, ⟨0, 0⟩] : Fin 6 → ReflectionInteger) k)) = _
    funext k
    fin_cases k <;> norm_num [reflectionEvaluation_apply]
  rw [v0] at h0
  rw [v2] at h2
  rw [v7] at h7
  rw [v17] at h17
  rw [v306] at h306
  rw [v374] at h374
  have hw : skelg34_omega - 1 ≠ 0 := by
    intro he
    have he' : skelg34_omega = 1 := sub_eq_zero.mp he
    have hc := g34h_omega_sq_add
    rw [he'] at hc
    norm_num at hc
  ext i k
  have e0 := congrFun h0 i
  have e2 := congrFun h2 i
  have e7 := congrFun h7 i
  have e17 := congrFun h17 i
  have e306 := congrFun h306 i
  have e374 := congrFun h374 i
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at e0 e2 e7 e17 e306 e374
  have e5 : M i 5 = N i 5 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (skelg34_omega - 1) * (M i 5 - N i 5) = 0 by
      linear_combination (e2 + skelg34_omega * e7 - skelg34_omega * e0) / 3)).resolve_left hw
  fin_cases k
  · change M i 0 = N i 0
    linear_combination e17 / 3 + e5
  · change M i 1 = N i 1
    linear_combination e0 / 3 - e7 / 3 + e5
  · change M i 2 = N i 2
    linear_combination e0 / 3 + e5
  · change M i 3 = N i 3
    linear_combination e306 / 3 + e5
  · change M i 4 = N i 4
    linear_combination e17 / 3 - e374 / 3 + e5
  · exact e5

end HodgeLean.Foundations.Program.G34Native
