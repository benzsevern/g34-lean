module

public import HodgeLean.Foundations.Program.G34Native.BoundaryMonodromyCertificate
public import HodgeLean.Foundations.HermitianForm

/-! # An explicit inverse of the first printed block `X₁`

Foundations copies of `HodgeLean.Papers.g34b_ω_eq_aux`, `HodgeLean.Papers.g34b_X₀inv` and
`HodgeLean.Papers.g34b_X₀_mul_inv_aux` (`Papers/G34BoundaryProofs.lean`), with the same matrix
entries and proof routes (the simp sets name the numeral `re`/`im` lemmas that the Papers context
supplies), so that Foundations files need not import `HodgeLean.Papers`. -/

@[expose] public section

noncomputable section

open Matrix
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

local notation "𝕂" => QuadraticAlgebra ℚ (-3) 0

/-- The cube root of unity in the coordinates `re + im • √-3` (copy of
`HodgeLean.Papers.g34b_ω_eq_aux`). -/
theorem g34b_ω_eq_found : g34b_ω = ⟨-1/2, 1/2⟩ := by
  rw [g34b_ω, div_eq_iff (by norm_num)]
  ext <;> simp [QuadraticAlgebra.omega, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> norm_num

/-- An explicit inverse of `X₁` (copy of `HodgeLean.Papers.g34b_X₀inv` for layering; equality
checked in `HodgeLean.Papers.G34BoundaryInverseChecks.X₀inv_found_eq`). -/
def g34b_X₀inv_found : Matrix (Fin 4) (Fin 4) 𝕂 :=
  !![⟨4/3, 0⟩, ⟨-1/3, 0⟩, ⟨-1/6, -1/6⟩, ⟨-1/3, 1/3⟩;
    ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩;
    ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1/2, -1/2⟩;
    ⟨-1/3, -1/3⟩, ⟨-1/6, 1/6⟩, ⟨1/6, 1/6⟩, ⟨4/3, 0⟩]

/-- `X₁ * X₁⁻¹ = 1` (copy of `HodgeLean.Papers.g34b_X₀_mul_inv_aux` for
layering; equality checked in `HodgeLean.Papers.G34BoundaryInverseChecks.X₀_mul_inv_found_statement`). -/
theorem g34b_X₀_mul_inv_found : g34b_X 0 * g34b_X₀inv_found = 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [g34b_X, g34b_X₀inv_found, g34b_ω_eq_found, Matrix.mul_apply, Fin.sum_univ_four,
      QuadraticAlgebra.norm_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> norm_num

end HodgeLean.Foundations.Program.G34Native

#print axioms HodgeLean.Foundations.Program.G34Native.g34b_ω_eq_found
#print axioms HodgeLean.Foundations.Program.G34Native.g34b_X₀_mul_inv_found
