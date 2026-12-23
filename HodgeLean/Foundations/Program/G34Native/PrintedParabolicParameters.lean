module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicTuple

@[expose] public section

/-! # Root-line parameters of the printed parabolic cocycles -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The root line at a marked puncture, retaining the order of the printed tuple.
Source: G34 v1.5, Appendix A, uᵢ = λᵢ v⌈i/2⌉. -/
def parabolicRootAt (i : Fin 20) : Fin 6 → ParabolicK :=
  g34h_root g34b_ω ⟨i.val / 2, by omega⟩

/-- Root-line cocycle values specified by twenty scalars.
Source: G34 v1.5, Appendix A, the paragraph "The basis". -/
def parabolicValues (a : Fin 20 → ParabolicK) (i : Fin 20) : Fin 6 → ParabolicK :=
  a i • parabolicRootAt i

/-- The parameters of Lemma 7.2 associated with root-line values are uᵢ/2.
Source: G34 v1.5, Lemma 7.2 and Appendix A; sᵢvᵢ = -vᵢ. -/
def parabolicParameters (a : Fin 20 → ParabolicK) (i : Fin 20) : Fin 6 → ParabolicK :=
  (a i / 2) • parabolicRootAt i

/-- A reflection acts as minus one on its own printed root.
Source: G34 v1.5, Appendix A, the reflection formula. -/
theorem parabolic_reflection_root (i : Fin 10) :
    g34h_refl g34b_ω i *ᵥ g34h_root g34b_ω i = -g34h_root g34b_ω i := by
  have hn : g34h_rootNorm g34b_ω i ≠ 0 := by
    rw [g34h_rootNorm_eq _ parabolic_omega_relation]
    fin_cases i <;> norm_num
  rw [g34h_refl, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  simp only [op_smul_eq_smul]
  change g34h_root g34b_ω i - (2 / g34h_rootNorm g34b_ω i) •
    (g34h_rootNorm g34b_ω i • g34h_root g34b_ω i) = -g34h_root g34b_ω i
  rw [smul_smul, div_mul_cancel₀ _ hn]
  module

/-- The chosen parameters give exactly the specified root-line cocycle values.
Source: G34 v1.5, Lemma 7.2, cᵢ = (1-Tᵢ)aᵢ. -/
theorem parabolicParameters_c (a : Fin 20 → ParabolicK) (i : Fin 20) :
    pc_c printedParabolicTuple (parabolicParameters a) i = parabolicValues a i := by
  unfold pc_c HodgeLean.Foundations.Library.ParabolicCohomology.loopValue printedParabolicTuple g34h_tuple parabolicParameters
    parabolicValues parabolicRootAt
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, parabolic_reflection_root]
  module

/-- Adjacent equal involutions cancel in the prefix product.
Source: G34 v1.5, Appendix A, the ordered paired reflection tuple. -/
theorem printedParabolicTuple_prefix (i : Fin 20) :
    pc_Q printedParabolicTuple i =
      if i.val % 2 = 0 then 1 else printedParabolicTuple i := by
  rw [pc_Q_eq_take]
  fin_cases i <;>
    norm_num [List.ofFn_succ, printedParabolicTuple, g34h_tuple] <;>
    simp only [← mul_assoc, printedParabolicReflection_square, one_mul, mul_one]

#print axioms parabolic_reflection_root
#print axioms parabolicParameters_c
#print axioms printedParabolicTuple_prefix
end HodgeLean.Foundations.Program.G34Native
