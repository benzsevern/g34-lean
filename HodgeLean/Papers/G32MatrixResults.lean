module

public import HodgeLean.Foundations.Program.G32GroupDefs
public import HodgeLean.Papers.G32CocycleDefs
public import HodgeLean.Papers.G32MatrixAlgebra
public import HodgeLean.Papers.QS3ClassData

@[expose] public section






namespace HodgeLean.Papers

open Polynomial Matrix

local notation "C" => Polynomial.C
open scoped Kronecker

/-! ## Item 1: G32 Proposition 4.5, the character identity (Appendix B, Table 2) -/

/-- **`r₁` is unitary.** For a complex cube root of unity `ω ≠ 1`, the printed matrix `r₁` is
unitary for the standard Hermitian form of `ℂ⁴`.
Source: G32 v0.16, Appendix A ("They are unitary for the standard Hermitian form"). -/
theorem papers_g32_r1_unitary (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    g32R1 ω ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  papers_g32_r1_unitary_aux ω hω

/-- **`r₂` is unitary.** For a complex cube root of unity `ω ≠ 1`, the printed matrix `r₂` is
unitary for the standard Hermitian form of `ℂ⁴`.
Source: G32 v0.16, Appendix A ("They are unitary for the standard Hermitian form"). -/
theorem papers_g32_r2_unitary (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    g32R2 ω ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  papers_g32_r2_unitary_aux ω hω

/-- **`x` is unitary.** For a complex cube root of unity `ω ≠ 1`, the printed matrix `x` is
unitary for the standard Hermitian form of `ℂ⁴`.
Source: G32 v0.16, Appendix A ("They are unitary for the standard Hermitian form"). -/
theorem papers_g32_x_unitary (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    g32X ω ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  papers_g32_x_unitary_aux ω hω

/-- **`y` is unitary.** For a complex cube root of unity `ω ≠ 1`, the printed matrix `y` is
unitary for the standard Hermitian form of `ℂ⁴`.
Source: G32 v0.16, Appendix A ("They are unitary for the standard Hermitian form"). -/
theorem papers_g32_y_unitary (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    g32Y ω ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  papers_g32_y_unitary_aux ω hω

/-- **Product one.** `r₁ r₂ x y = 1`, over any field of characteristic zero and for any `ω` with
`ω² + ω + 1 = 0`.
Source: G32 v0.16, Appendix A ("`r₁ r₂ x y = 1`"). -/
theorem papers_g32_tuple_prod {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    g32R1 ω * g32R2 ω * g32X ω * g32Y ω = 1 :=
  papers_g32_tuple_prod_aux ω hω

/-- **Eigenvalues of `r₁`.** The characteristic polynomial of `r₁` is `(X − ω)(X − 1)³`: eigenvalues
`(ω, 1, 1, 1)` with multiplicity.
Source: G32 v0.16, Appendix A ("`r₁` has eigenvalues `(ω,1,1,1)`"). -/
theorem papers_g32_r1_charpoly {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32R1 ω).charpoly = (X - C ω) * (X - 1) ^ 3 :=
  papers_g32_r1_charpoly_aux ω hω

/-- **Eigenvalues of `r₂`.** The characteristic polynomial of `r₂` is `(X − ω²)(X − 1)³`.
Source: G32 v0.16, Appendix A ("`r₂` has `(ω²,1,1,1)`"). -/
theorem papers_g32_r2_charpoly {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32R2 ω).charpoly = (X - C (ω ^ 2)) * (X - 1) ^ 3 :=
  papers_g32_r2_charpoly_aux ω hω

/-- **`x²` and `x⁴`.** `x²` has eigenvalues `(1, 1, −1, −1)` (characteristic polynomial
`(X − 1)²(X + 1)²`) and `x⁴ = 1`.
Source: G32 v0.16, Appendix A ("with `x²` of eigenvalues `(1,1,−1,−1)` and `x⁴ = 1`"). -/
theorem papers_g32_x_sq {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32X ω * g32X ω).charpoly = (X - 1) ^ 2 * (X + 1) ^ 2 ∧ g32X ω ^ 4 = 1 :=
  papers_g32_x_sq_aux ω hω

/-- **`y` has order three**, with eigenvalues `(ω, ω, ω², ω²)`: its characteristic polynomial is
`(X − ω)²(X − ω²)²`, `y³ = 1` and `y ≠ 1`.
Source: G32 v0.16, Appendix A ("`y` has order three with eigenvalues `(ω,ω,ω²,ω²)`"). -/
theorem papers_g32_y_charpoly {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32Y ω).charpoly = (X - C ω) ^ 2 * (X - C (ω ^ 2)) ^ 2 ∧ g32Y ω ^ 3 = 1 ∧ g32Y ω ≠ 1 :=
  papers_g32_y_charpoly_aux ω hω

/-- **`det r₁ = ω`.**
Source: G32 v0.16, Appendix A ("`det r₁ = ω`"). -/
theorem papers_g32_r1_det {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32R1 ω).det = ω :=
  papers_g32_r1_det_aux ω hω

end HodgeLean.Papers
