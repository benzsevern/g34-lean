module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Block

/-! The deposited monodromy logarithms and their square-zero certificate. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Papers

local notation "𝕂" => QuadraticAlgebra ℚ (-3) 0

/-- **The primitive cube root of unity** `ω = (-1 + √-3) / 2` of the printed matrices; in
`QuadraticAlgebra ℚ (-3) 0` the generator `QuadraticAlgebra.omega` is `√-3`.
Source: G34 v1.5, Appendix A ("Write elements of `K = ℚ(ω)` as `a + bω`"). -/
def g34b_ω : 𝕂 := (-1 + QuadraticAlgebra.omega) / 2

example : g34b_ω = (-1 + QuadraticAlgebra.omega) / 2 := rfl

/-- **The seventeen printed blocks** `X₁, …, X₁₇` (index `j` here is `X_{j+1}` there), the
upper-right `4 × 4` blocks of the logarithms `N_j` in the basis `b₁, …, b₈`.
Source: G34 v1.5, Appendix A, paragraph "The matrices". -/
def g34b_X : Fin 17 → Matrix (Fin 4) (Fin 4) 𝕂 :=
  let w := g34b_ω
  ![!![2, 1/3 - 1/3*w, 1/3 + 2/3*w, -w; 2 + w, 2, 0, 2 + w; -1 - 2*w, 0, 2, -1 + w;
      1 + w, 1/3 - 1/3*w, -2/3 - 1/3*w, 2],
    !![2, -2*w, -2/3 + 2/3*w, 2 - 2*w; 6 + 6*w, 6, -4 - 2*w, 12 + 6*w;
      -4 - 2*w, -2 + 2*w, 2, -6; 4 + 2*w, 2 - 2*w, -2, 6],
    !![0, 0, 0, 0; 0, 3, -w, 3 + 3*w; 0, 1 + w, 3, 3*w; 0, -w, -1 - w, 3],
    !![0, 0, 0, 0; 0, 2, 0, 2 + w; 0, 0, 2, -1 + w; 0, 1/3 - 1/3*w, -2/3 - 1/3*w, 2],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 4, -2 + 2*w; 0, 0, -4/3 - 2/3*w, 3],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 2, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 2, -1 + w; 0, 0, -2/3 - 1/3*w, 2],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 2],
    !![2, 2, -4/3 - 2/3*w, 2; 6, 6, -4 - 2*w, 6; -2 + 2*w, -2 + 2*w, 2, -2 + 2*w;
      2, 2, -4/3 - 2/3*w, 2],
    !![3, 2 - w, -2 - w, 3; 9 + 3*w, 8, -5 - 4*w, 9 + 3*w; -3 + 3*w, -1 + 4*w, 3, -3 + 3*w;
      3, 2 - w, -2 - w, 3],
    !![5, 4/3 - 7/3*w, -4/3 + 1/3*w, 3 - 2*w; 11 + 7*w, 8, -5 - 3*w, 11 + 4*w;
      -5 - w, -2 + 3*w, 4, -5 + 2*w; 5 + 2*w, 7/3 - 4/3*w, -7/3 - 2/3*w, 5],
    !![7, 2/3 - 11/3*w, -2/3 + 5/3*w, 3 - 4*w; 13 + 11*w, 9, -5 - 2*w, 13 + 5*w;
      -7 - 5*w, -3 + 2*w, 5, -7 + w; 7 + 4*w, 8/3 - 5/3*w, -8/3 - 1/3*w, 7],
    !![5, 4/3 - 7/3*w, -1/3 + 4/3*w, 3 - 2*w; 11 + 7*w, 8, -3, 11 + 4*w;
      -5 - 4*w, -3, 3, -5 - w; 5 + 2*w, 7/3 - 4/3*w, -4/3 + 1/3*w, 5],
    !![2, 4/3 - 4/3*w, -4/3 - 2/3*w, 2; 8 + 4*w, 8, -4 - 4*w, 8 + 4*w;
      -2 + 2*w, 4*w, 2, -2 + 2*w; 2, 4/3 - 4/3*w, -4/3 - 2/3*w, 2],
    !![0, 0, 0, 0; 0, 2, -2 - 2*w, 4 + 2*w; 0, 2*w, 2, -2 + 2*w;
      0, 2/3 - 2/3*w, -4/3 - 2/3*w, 2],
    !![2, -w, 1/3 + 2/3*w, 1 - w; 3 + 3*w, 3, -2 - w, 6 + 3*w; -1 - 2*w, -1 + w, 2, -3;
      2 + w, 1 - w, -1, 3],
    !![2, 2/3 - 2/3*w, 0, 2; 4 + 2*w, 2, 0, 4 + 2*w; 0, 0, 0, 0;
      2, 2/3 - 2/3*w, 0, 2]]

/-- The sixth block `X₆` has the single entry `2` at position `(3, 3)`. -/
example : g34b_X 5 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 2, 0; 0, 0, 0, 0] := rfl

/-- **The logarithms** `N_j = (0 X_j; 0 0)` in the basis `b₁, …, b₈` of `V_par`, the first four
coordinates (`Sum.inl`) being `b₁, …, b₄`.
Source: G34 v1.5, Appendix A ("In this basis every `N_j` has the block form"). -/
def g34b_N (j : Fin 17) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) 𝕂 :=
  Matrix.fromBlocks 0 (g34b_X j) 0 0

example (j : Fin 17) : (g34b_N j).toBlocks₁₂ = g34b_X j := by
  simp [g34b_N]

section

variable {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}

/-- **(H1)**: `N_j N_k = 0` for all `j, k`.
Source: G34 v1.5, Section 8, condition (H1). -/
def g34b_H1 (N : Fin r → Matrix m m 𝕂) : Prop :=
  ∀ j k, N j * N k = 0

example : g34b_H1 (fun _ : Fin 3 => (0 : Matrix (Fin 2) (Fin 2) 𝕂)) := fun _ _ => by simp

end

/-- **The monodromy logarithms of Lemma 8.2** `M_j = ε c_j N_j`, mapped to `ℂ` along `ι`, for a
sign `ε` and multiplicities `c_j`.
Source: G34 v1.5, Lemma 8.2 (logarithm `ε c_j N_j` after the base change
`w_j^{|Z(G)| k_j m_j} = q_j`) and Section 8 (`M_j = ε c_j N_j`). -/
def g34b_Mlog (ι : 𝕂 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ) (j : Fin 17) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
  ((ε * c j : ℤ) : ℂ) • (g34b_N j).map ι

example (ι : 𝕂 →+* ℂ) (j : Fin 17) : g34b_Mlog ι 1 (fun _ => 1) j = (g34b_N j).map ι := by
  simp [g34b_Mlog]

theorem g34b_h1_aux : g34b_H1 g34b_N := by
  intro j k
  simp [g34b_N, Matrix.fromBlocks_multiply]

/-- **(H1) for the printed logarithms**: `N_j N_k = 0`, from the block form `(0 X_j; 0 0)`.
Source: G34 v1.5, Appendix A ("(H1) is the block form itself"). -/
theorem g34b_h1 : g34b_H1 g34b_N :=
  g34b_h1_aux

example : g34b_N 0 * g34b_N 16 = 0 := g34b_h1 0 16

#print axioms g34b_h1_aux
#print axioms g34b_h1

end HodgeLean.Papers
