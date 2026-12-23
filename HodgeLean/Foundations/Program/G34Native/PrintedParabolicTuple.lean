module

public import HodgeLean.Papers.G34Family
public import HodgeLean.Papers.G34Boundary
public import HodgeLean.Foundations.Program.ParabolicCohomology

@[expose] public section

/-! # The printed reflection local system over its character field -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The character field in the square-root convention of the boundary certificate.
Source: G34 v1.5, Section 7 and Appendix A. -/
abbrev ParabolicK := QuadraticAlgebra ℚ (-3) 0

/-- Rational coordinates of the specified primitive root.
Source: G34 v1.5, Appendix A, ω = (-1+√-3)/2. -/
theorem parabolic_omega_coordinates : g34b_ω = (⟨-1/2, 1/2⟩ : ParabolicK) := by
  rw [g34b_ω, div_eq_iff two_ne_zero]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

/-- The root-of-unity relation in the retained character field.
Source: G34 v1.5, Appendix A; the definition of `g34b_ω`. -/
theorem parabolic_omega_relation : g34b_ω ^ 2 + g34b_ω + 1 = 0 := by
  rw [parabolic_omega_coordinates]
  ext <;> norm_num [pow_two, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Conjugation uses the same root as the printed reflection formula.
Source: G34 v1.5, Appendix A, ω̄ = -1-ω. -/
theorem parabolic_omega_star : star g34b_ω = -1 - g34b_ω := by
  rw [parabolic_omega_coordinates]
  ext <;> norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- The actual twenty reflection matrices, with coefficients in K.
Source: G34 v1.5, Appendix A, the ordered tuple (s₁,s₁,…,s₁₀,s₁₀). -/
def printedParabolicTuple : Fin 20 → Matrix (Fin 6) (Fin 6) ParabolicK :=
  g34h_tuple g34b_ω

/-- The local system satisfies the sphere's product relation.
Source: G34 v1.5, Appendix A; `g34h_tuple_prod`. -/
theorem printedParabolicTuple_product : (List.ofFn printedParabolicTuple).prod = 1 :=
  g34h_tuple_prod _ parabolic_omega_relation

/-- Each local operator is its own inverse over the retained character field.
Source: G34 v1.5, Appendix A; `g34h_refl_sq`. -/
theorem printedParabolicReflection_square (i : Fin 10) :
    g34h_refl g34b_ω i * g34h_refl g34b_ω i = 1 :=
  g34h_refl_sq _ parabolic_omega_relation i

/-- The conjugated printed root is its coordinatewise field conjugate.
Source: G34 v1.5, Appendix A, the standard Hermitian pairing. -/
theorem parabolic_root_star (i : Fin 10) :
    star (g34h_root g34b_ω i) = g34h_root (-1 - g34b_ω) i := by
  funext k
  fin_cases i <;> fin_cases k <;> simp [g34h_root, parabolic_omega_star]

/-- Reflection matrices are self-adjoint for the standard fibre form.
Source: G34 v1.5, Appendix A, s = 1-2vvᴴ/⟨v,v⟩. -/
theorem printedParabolicReflection_adjoint (i : Fin 10) :
    (g34h_refl g34b_ω i)ᴴ = g34h_refl g34b_ω i := by
  have hn : star (g34h_rootNorm g34b_ω i) = g34h_rootNorm g34b_ω i := by
    rw [g34h_rootNorm_eq _ parabolic_omega_relation]
    fin_cases i <;> norm_num
  have hs := parabolic_root_star i
  rw [g34h_refl, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, star_div₀, show star (2 : ParabolicK) = 2 by norm_num, hn]
  congr 2
  apply Matrix.ext
  intro j k
  simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul]
  have hj := congrFun hs j
  have hk := congrFun hs k
  change star (g34h_root g34b_ω i j) = _ at hj
  change star (g34h_root g34b_ω i k) = _ at hk
  change star (g34h_root (-1 - g34b_ω) i j) * star (g34h_root g34b_ω i k) = _
  rw [hk, ← hj, star_star, mul_comm]

/-- The standard positive fibre form is invariant under every local monodromy.
Source: G34 v1.5, Section 7 and Appendix A. -/
theorem printedParabolicTuple_unitary (i : Fin 20) :
    (printedParabolicTuple i)ᴴ * (1 : Matrix (Fin 6) (Fin 6) ParabolicK) *
      printedParabolicTuple i = 1 := by
  change (g34h_refl g34b_ω _)ᴴ * 1 * g34h_refl g34b_ω _ = 1
  rw [Matrix.mul_one, printedParabolicReflection_adjoint,
    printedParabolicReflection_square]

#print axioms printedParabolicTuple_product
#print axioms printedParabolicReflection_square
#print axioms printedParabolicReflection_adjoint
#print axioms printedParabolicTuple_unitary
end HodgeLean.Foundations.Program.G34Native
