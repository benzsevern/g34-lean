module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicTuple

@[expose] public section

/-! # Separation of the printed reflection fixed spaces over K -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Six conjugated roots chosen from the original ten, as row functionals.
Source: G34 v1.5, Appendix A; rows v₁,v₂,v₃,v₇,v₉,v₁₀. -/
def parabolicRootRows : Matrix (Fin 6) (Fin 6) ParabolicK :=
  fun i j => g34h_root (-1-g34b_ω) (![0,1,2,6,8,9] i) j

/-- Exact inverse coefficients for the six retained root functionals.
Source: direct inversion of the six roots in G34 v1.5, Appendix A. -/
def parabolicRootRowsInverse : Matrix (Fin 6) (Fin 6) ParabolicK :=
!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1/3⟩, ⟨1/2, 1/6⟩, ⟨1, 0⟩, ⟨-1/2, -1/6⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/6⟩, ⟨-1/2, 1/6⟩, ⟨0, 0⟩, ⟨1/2, -1/6⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/6⟩, ⟨1/2, 1/6⟩, ⟨0, 0⟩, ⟨-1/2, -1/6⟩;
    ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/6⟩, ⟨0, -1/3⟩, ⟨-1/2, -1/2⟩, ⟨0, 1/3⟩;
    ⟨-1/2, -1/2⟩, ⟨1, 0⟩, ⟨1/2, 1/6⟩, ⟨0, 2/3⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/6⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/6⟩, ⟨-1/2, 1/6⟩, ⟨0, 0⟩, ⟨-1/2, -1/6⟩]

/-- The six root functionals separate all six coordinates, by an exact left inverse.
Source: the preceding explicit matrix, checked over ℚ(√-3). -/
theorem parabolicRootRows_leftInverse : parabolicRootRowsInverse * parabolicRootRows = 1 := by
  decide +kernel

/-- An actual nonzero coordinate in each of the original roots.
Source: G34 v1.5, Appendix A, the ten root vectors. -/
theorem parabolic_root_pivot (i : Fin 10) :
    g34h_root g34b_ω i (![0,0,1,0,0,0,2,0,0,1] i) = 1 := by
  fin_cases i <;> rfl

/-- A vector fixed by one reflection is orthogonal to its root.
Source: G34 v1.5, Appendix A, sᵢ=1-2vᵢvᵢᴴ/⟨vᵢ,vᵢ⟩. -/
theorem parabolic_fixed_root_pairing (x : Fin 6 → ParabolicK) (i : Fin 10)
    (hx : g34h_refl g34b_ω i *ᵥ x = x) :
    g34h_root (-1-g34b_ω) i ⬝ᵥ x = 0 := by
  have hn : g34h_rootNorm g34b_ω i ≠ 0 := by
    rw [g34h_rootNorm_eq _ parabolic_omega_relation]
    fin_cases i <;> norm_num
  rw [g34h_refl, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec] at hx
  have h := congrFun hx (![0,0,1,0,0,0,2,0,0,1] i)
  simp only [Pi.sub_apply, Pi.smul_apply, op_smul_eq_smul,
    smul_eq_mul, parabolic_root_pivot, mul_one] at h
  have hz : (2 / g34h_rootNorm g34b_ω i) *
      (g34h_root (-1-g34b_ω) i ⬝ᵥ x) = 0 := by linear_combination -h
  exact (mul_eq_zero.mp hz).resolve_left (div_ne_zero (by norm_num) hn)

/-- A vector fixed by all local monodromies of the printed tuple is zero.
Source: G34 v1.5, Appendix A; the six root functionals have an explicit left inverse. -/
theorem printedParabolicTuple_fixed : pc_fixed printedParabolicTuple = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hf : ∀ j, printedParabolicTuple j *ᵥ x = x := by
    simpa only [pc_fixed_unfold, pc_localFixed_unfold, Submodule.mem_iInf, LinearMap.mem_ker,
      Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] using hx
  have hp : ∀ i : Fin 10, g34h_root (-1-g34b_ω) i ⬝ᵥ x = 0 := by
    intro i
    apply parabolic_fixed_root_pairing
    have h := hf ⟨2*i.val, by omega⟩
    simpa only [printedParabolicTuple, g34h_tuple, Nat.mul_div_cancel_left _ (by omega : 0 < 2)] using h
  have hz : parabolicRootRows *ᵥ x = 0 := funext fun i => hp _
  have h := congrArg (fun y => parabolicRootRowsInverse *ᵥ y) hz
  rw [Matrix.mulVec_mulVec, parabolicRootRows_leftInverse, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact (Submodule.mem_bot _).2 h

#print axioms parabolicRootRows_leftInverse
#print axioms parabolic_root_pivot
#print axioms parabolic_fixed_root_pairing
#print axioms printedParabolicTuple_fixed
end HodgeLean.Foundations.Program.G34Native
