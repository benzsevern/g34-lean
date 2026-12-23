module

public import HodgeLean.Foundations.Program.FoundationVocabDefs
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicTuple
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberMarking
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodMembership

/-! # Model coordinates carrying the model polarization to the Appendix A cells' Hermitian form

The cells' Hermitian form on `K⁸ = (Fin 4 ⊕ Fin 4) → K`, `K = ℚ(√-3)`, is
`cellsForm u v = ūᵀ (ϑ S) v` with `ϑ S = g34b_hGram` (G34 v1.5, Section 7, `h = ϑ𝒮`, and the
Gram matrix of `𝒮` printed in Appendix A). This file

* writes `S` in blocks `[[0, B], [-B, C]]` with `B = diag(3, 1, 1, 3)` and checks that the
  printed block `C` is skew-Hermitian (`cellsC_skew`);
* gives an explicit change of coordinates `cellsMatrix` (a shear, a diagonal rescaling and a
  hyperbolic split) with `cellsMatrixᴴ (ϑ S) cellsMatrix = diag(1, 1, 1, 1, -1, -1, -1, -1)`, the
  diagonal `weil_model_diagonal 3 1` of the period model (`cellsMatrix_form`). So the two
  Hermitian forms are isometric over `K` with scale `1`: both have rank 8, signature `(4, 4)`
  and determinant class `1` in `ℚˣ / N(Kˣ)`;
* composes it with the model's diagonal marking `weil_member_model_marking` to obtain
  `modelCoords seed : HQ (weil_period_fibre 3 1 _ seed) ≃ₗ[ℚ] K⁸`, which carries the quadratic
  action to multiplication by `ϑ` (`modelCoords_J`) and the model polarization form to the
  `ϑ`-coefficient of `cellsForm` (`modelCoords_form`).

The diagonal marking is an existence statement (Landherr's classification), read by
`Classical.choose`; `modelCoordsK_hermitian` characterises the composite. -/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.HermitianForm HodgeLean.Foundations.WeilHermitian

namespace HodgeLean.Foundations.Program.G34Native.G34ModelCoordinates

local notation "𝕂" => QuadraticAlgebra ℚ (-3) 0
local notation "Idx" => (Fin 4 ⊕ Fin 4)

/-! ### The cells' Hermitian form -/

set_option maxHeartbeats 400000 in
/-- The Hermitian form of the Appendix A cells, `h(u, v) = ūᵀ (ϑ S) v` on `K⁸`.
Source: G34 v1.5, Section 7 (`h = ϑ𝒮`) and Appendix A (the Gram matrix of `𝒮`); `g34b_hGram`. -/
def cellsForm : (Idx → 𝕂) →ₗ⋆[𝕂] (Idx → 𝕂) →ₗ[𝕂] 𝕂 :=
  LinearMap.mk₂'ₛₗ (starRingEnd 𝕂) (RingHom.id 𝕂) (fun u v ↦ star u ⬝ᵥ (g34b_hGram *ᵥ v))
    (fun u u' v ↦ by simp only [star_add, add_dotProduct])
    (fun c u v ↦ by simp only [star_smul, smul_dotProduct, starRingEnd_apply])
    (fun u v v' ↦ by simp only [mulVec_add, dotProduct_add])
    (fun c u v ↦ by simp only [mulVec_smul, dotProduct_smul, RingHom.id_apply])

theorem cellsForm_apply (u v : Idx → 𝕂) : cellsForm u v = star u ⬝ᵥ (g34b_hGram *ᵥ v) := rfl

set_option maxHeartbeats 400000 in
/-- Reading a sesquilinear Gram matrix through a coordinate change.
Source: `Matrix.star_mulVec`, `Matrix.dotProduct_mulVec`. -/
theorem form_mulVec (P M : Matrix Idx Idx 𝕂) (u v : Idx → 𝕂) :
    star (P *ᵥ u) ⬝ᵥ (M *ᵥ (P *ᵥ v)) = star u ⬝ᵥ ((Pᴴ * M * P) *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

/-! ### Blocks of `S` -/

/-- The diagonal `(3, 1, 1, 3)` of the upper-right block of `S`.
Source: G34 v1.5, Appendix A (upper-right block `diag(3, 1, 1, 3)`). -/
def cellsBd : Fin 4 → 𝕂 := ![3, 1, 1, 3]

/-- The inverse diagonal `(1/3, 1, 1, 1/3)`.
Source: G34 v1.5, Appendix A (upper-right block `diag(3, 1, 1, 3)`); entrywise inverse of `cellsBd`. -/
def cellsBdInv : Fin 4 → 𝕂 := ![3⁻¹, 1, 1, 3⁻¹]

/-- The lower-right block `C` of `S`, as printed.
Source: G34 v1.5, Appendix A; `g34b_S`. -/
def cellsC : Matrix (Fin 4) (Fin 4) 𝕂 := g34b_S.toBlocks₂₂

theorem cellsBd_mul_inv (i : Fin 4) : cellsBd i * cellsBdInv i = 1 := by
  fin_cases i <;> norm_num [cellsBd, cellsBdInv]

theorem star_cellsBd (i : Fin 4) : star (cellsBd i) = cellsBd i := by
  fin_cases i <;> simp [cellsBd]

theorem star_cellsBdInv (i : Fin 4) : star (cellsBdInv i) = cellsBdInv i := by
  fin_cases i <;> simp [cellsBdInv]

set_option maxHeartbeats 400000 in
/-- `S = [[0, B], [-B, C]]` with `B = diag(3, 1, 1, 3)`; the lower-left block `D` of Appendix A
is `-B`.
Source: G34 v1.5, Appendix A; `g34b_S`, `g34b_D`. -/
theorem g34b_S_eq_blocks :
    g34b_S = fromBlocks 0 (diagonal cellsBd) (-diagonal cellsBd) cellsC := by
  refine Matrix.ext fun a b ↦ ?_
  rcases a with i | i <;> rcases b with j | j
  · rfl
  · rfl
  · fin_cases i <;> fin_cases j <;> simp [g34b_S, g34b_D, cellsBd]
  · rfl

set_option maxHeartbeats 400000 in
/-- The printed block `C` is skew-Hermitian, so `𝒮` is skew-Hermitian and `h = ϑ𝒮` Hermitian.
Source: G34 v1.5, Appendix A (the Gram matrix of the skew-Hermitian form); entrywise check. -/
theorem cellsC_skew : cellsCᴴ = -cellsC := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [cellsC, g34b_S, parabolic_omega_coordinates, conjTranspose_apply,
      toBlocks₂₂, of_apply, fromBlocks_apply₂₂] <;>
    ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one] <;> norm_num

theorem star_cellsC (i j : Fin 4) : star (cellsC j i) = -cellsC i j :=
  congrFun (congrFun cellsC_skew i) j

/-! ### The change of coordinates -/

/-- The shear block `X = ½ B⁻¹ C`.
Source: G34 v1.5, Appendix A (the blocks `B`, `C` of `S`); Scharlau, Quadratic and Hermitian Forms,
Ch. 7, §1 (clearing a block against a Lagrangian), citation not checked against the text. -/
def cellsX : Matrix (Fin 4) (Fin 4) 𝕂 := (2⁻¹ : 𝕂) • (diagonal cellsBdInv * cellsC)

/-- The shear `[[1, X], [0, 1]]`, which clears the lower-right block of `ϑ S`. Source: Scharlau,
Quadratic and Hermitian Forms, Ch. 7, §1, citation not checked against the text; `shear_block`. -/
def cellsShear : Matrix Idx Idx 𝕂 := fromBlocks 1 cellsX 0 1

/-- The rescaling diagonal `a = -(ϑ / 3) B⁻¹`, so that `ϑ B a = 1`.
Source: G34 v1.5, Section 7 (`h = ϑ𝒮`, `ϑ = √-3`) and Appendix A (`B = diag(3, 1, 1, 3)`). -/
def cellsScaleDiag : Fin 4 → 𝕂 := fun i ↦ -(3⁻¹ * (QuadraticAlgebra.omega : 𝕂)) * cellsBdInv i

/-- The rescaling `[[1, 0], [0, diag a]]`. Source: Scharlau, Quadratic and Hermitian Forms, Ch. 7,
§1 (hyperbolic normal form), citation not checked against the text; `scale_entry`. -/
def cellsScale : Matrix Idx Idx 𝕂 := fromBlocks 1 0 0 (diagonal cellsScaleDiag)

/-- The hyperbolic split `[[1, 1], [½, -½]]`.
Source: Scharlau, Quadratic and Hermitian Forms, Ch. 7, §1 (the hyperbolic plane is
`⟨1⟩ ⊥ ⟨-1⟩` when `2` is invertible), citation not checked against the text. -/
def cellsSplit : Matrix Idx Idx 𝕂 := fromBlocks 1 1 ((2⁻¹ : 𝕂) • 1) (-((2⁻¹ : 𝕂) • 1))

/-- The explicit coordinate change of the cells: shear, rescaling, hyperbolic split. Source: G34
v1.5, Appendix A (the block form of `S`); Scharlau, Quadratic and Hermitian Forms, Ch. 7, §1 (a
regular Hermitian space with a Lagrangian is hyperbolic), citation not checked against the text. -/
def cellsMatrix : Matrix Idx Idx 𝕂 := cellsShear * cellsScale * cellsSplit

theorem omega_sq_eq : (QuadraticAlgebra.omega : 𝕂) * (QuadraticAlgebra.omega : 𝕂) = -3 := by
  ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

theorem star_omega_eq : star (QuadraticAlgebra.omega : 𝕂) = -(QuadraticAlgebra.omega : 𝕂) := by
  ext <;> simp


set_option maxHeartbeats 400000 in
/-- The lower-right block after the shear vanishes: `-(ϑB) X + (Xᴴ (ϑB) + ϑC) = 0`. -/
theorem shear_block :
    -((QuadraticAlgebra.omega : 𝕂) • diagonal cellsBd) * cellsX +
      (cellsXᴴ * ((QuadraticAlgebra.omega : 𝕂) • diagonal cellsBd) +
        (QuadraticAlgebra.omega : 𝕂) • cellsC) = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  have hi := cellsBd_mul_inv i
  have hj := cellsBd_mul_inv j
  have hc := star_cellsC i j
  simp only [cellsX, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, smul_eq_mul, Matrix.zero_apply, star_mul, star_cellsBdInv,
    star_inv₀, star_ofNat, hc]
  linear_combination
    (-(2⁻¹ : 𝕂) * (QuadraticAlgebra.omega : 𝕂) * cellsC i j) * hi +
      (-(2⁻¹ : 𝕂) * (QuadraticAlgebra.omega : 𝕂) * cellsC i j) * hj

set_option maxHeartbeats 400000 in
/-- The shear carries `ϑ S` to `[[0, ϑB], [-ϑB, 0]]`.
Source: `g34b_S_eq_blocks`, `shear_block`. -/
theorem cellsShear_form :
    cellsShearᴴ * g34b_hGram * cellsShear =
      fromBlocks 0 ((QuadraticAlgebra.omega : 𝕂) • diagonal cellsBd)
        (-((QuadraticAlgebra.omega : 𝕂) • diagonal cellsBd)) 0 := by
  rw [show g34b_hGram = (QuadraticAlgebra.omega : 𝕂) • g34b_S from rfl, g34b_S_eq_blocks,
    fromBlocks_smul, cellsShear, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add, smul_zero, smul_neg]
  exact fromBlocks_inj.mpr ⟨rfl, rfl, rfl, shear_block⟩

theorem scale_entry (i : Fin 4) :
    (QuadraticAlgebra.omega : 𝕂) * (cellsBd i * cellsScaleDiag i) = 1 := by
  have hi := cellsBd_mul_inv i
  simp only [cellsScaleDiag]
  linear_combination (-(3⁻¹ : 𝕂) * (cellsBd i * cellsBdInv i)) * omega_sq_eq + hi

theorem scale_entry' (i : Fin 4) :
    -((QuadraticAlgebra.omega : 𝕂) * (star (cellsScaleDiag i) * cellsBd i)) = 1 := by
  have hi := cellsBd_mul_inv i
  simp only [cellsScaleDiag, star_mul, star_neg, star_inv₀, star_ofNat, star_omega_eq,
    star_cellsBdInv]
  linear_combination (-(3⁻¹ : 𝕂) * (cellsBd i * cellsBdInv i)) * omega_sq_eq + hi

set_option maxHeartbeats 400000 in
/-- The rescaling carries `[[0, ϑB], [-ϑB, 0]]` to `[[0, 1], [1, 0]]`.
Source: `scale_entry`, `scale_entry'`. -/
theorem cellsScale_form :
    cellsScaleᴴ * fromBlocks 0 ((QuadraticAlgebra.omega : 𝕂) • diagonal cellsBd)
        (-((QuadraticAlgebra.omega : 𝕂) • diagonal cellsBd)) 0 * cellsScale =
      fromBlocks 0 1 1 0 := by
  rw [cellsScale, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add, diagonal_conjTranspose]
  refine fromBlocks_inj.mpr ⟨rfl, ?_, ?_, rfl⟩
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_mul, diagonal_mul_diagonal, Matrix.smul_apply, diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      exact scale_entry i
    · exact smul_zero _
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_neg, Matrix.mul_smul, diagonal_mul_diagonal, Matrix.neg_apply,
      Matrix.smul_apply, diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [smul_eq_mul, Pi.star_apply]
      exact scale_entry' i
    · rw [smul_zero, neg_zero]

/-- The diagonal `diag(1, 1, 1, 1, -1, -1, -1, -1)` of the period model, in `K`.
Source: `weil_model_diagonal` (the Weil period model's diagonal Hermitian form,
`HodgeLean.Foundations.Program.WeilPeriod.WeilHermitianModel`). -/
def cellsDiag : Idx → 𝕂 := fun i ↦ algebraMap ℚ 𝕂 (weil_model_diagonal 3 1 i)

set_option maxHeartbeats 400000 in
theorem cellsDiag_eq : diagonal cellsDiag = fromBlocks 1 0 0 (-1) := by
  refine Matrix.ext fun a b ↦ ?_
  rcases a with i | i <;> rcases b with j | j <;> by_cases h : i = j <;>
    simp [cellsDiag, weil_model_diagonal, diagonal_apply, Matrix.one_apply, h]

set_option maxHeartbeats 400000 in
/-- The hyperbolic split carries `[[0, 1], [1, 0]]` to `diag(1, 1, 1, 1, -1, -1, -1, -1)`.
Source: `cellsDiag_eq`. -/
theorem cellsSplit_form :
    cellsSplitᴴ * fromBlocks 0 1 1 0 * cellsSplit = diagonal cellsDiag := by
  rw [cellsDiag_eq, cellsSplit, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [conjTranspose_one, conjTranspose_smul, conjTranspose_neg, star_inv₀, star_ofNat,
    Matrix.one_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
  refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;> refine Matrix.ext fun i j ↦ ?_ <;>
    by_cases h : i = j <;>
    simp [h, Matrix.one_apply] <;> norm_num

set_option maxHeartbeats 400000 in
/-- The explicit coordinate change carries the cells' Gram matrix `ϑ S` to the diagonal of the
period model: `cellsMatrixᴴ (ϑ S) cellsMatrix = diag(1, 1, 1, 1, -1, -1, -1, -1)`.
Source: `cellsShear_form`, `cellsScale_form`, `cellsSplit_form`. -/
theorem cellsMatrix_form : cellsMatrixᴴ * g34b_hGram * cellsMatrix = diagonal cellsDiag := by
  calc cellsMatrixᴴ * g34b_hGram * cellsMatrix =
      cellsSplitᴴ * (cellsScaleᴴ * (cellsShearᴴ * g34b_hGram * cellsShear) * cellsScale) *
        cellsSplit := by
        simp only [cellsMatrix, conjTranspose_mul, Matrix.mul_assoc]
    _ = diagonal cellsDiag := by rw [cellsShear_form, cellsScale_form, cellsSplit_form]

/-- The rescaling `[[1, 0], [0, c⁻¹]]` of the hyperbolic stage, for a scale `c` of the cells' form.
Source: G34 v1.5, Proposition 7.1 (the geometric form is a nonzero rational multiple `c h`);
`g34b_ParabolicPolarization`. -/
def cellsHypScale (c : 𝕂) : Matrix Idx Idx 𝕂 := fromBlocks 1 0 0 (c⁻¹ • 1)

set_option maxHeartbeats 400000 in
/-- The hyperbolic stage absorbs a real scale: `[[1, 0], [0, c⁻¹]]` carries `c [[0, 1], [1, 0]]`
to `[[0, 1], [1, 0]]`.
Source: `cellsHypScale`. -/
theorem cellsHypScale_form (c : 𝕂) (hc : c ≠ 0) (hs : star c = c) :
    (cellsHypScale c)ᴴ * (c • fromBlocks 0 1 1 0) * cellsHypScale c = fromBlocks 0 1 1 0 := by
  rw [cellsHypScale, fromBlocks_smul, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [conjTranspose_one, conjTranspose_zero, conjTranspose_smul, star_inv₀, hs, smul_zero,
    Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hc, mul_inv_cancel₀ hc, one_smul]

/-- The coordinate change for the scaled form `c (ϑ S)`: shear, rescaling, the scale `c⁻¹` on the
hyperbolic stage, split.
Source: `cellsMatrix`, `cellsHypScale`; G34 v1.5, Proposition 7.1. -/
def cellsMatrixScaled (c : 𝕂) : Matrix Idx Idx 𝕂 :=
  cellsShear * cellsScale * cellsHypScale c * cellsSplit

set_option maxHeartbeats 400000 in
/-- For a nonzero real scale `c`, `cellsMatrixScaled c` carries `c (ϑ S)` to the diagonal of the
period model (the scale-`c` form allowed by `g34b_ParabolicPolarization`, unconjugated branch).
Source: `cellsShear_form`, `cellsScale_form`, `cellsHypScale_form`, `cellsSplit_form`. -/
theorem cellsMatrixScaled_form (c : 𝕂) (hc : c ≠ 0) (hs : star c = c) :
    (cellsMatrixScaled c)ᴴ * (c • g34b_hGram) * cellsMatrixScaled c = diagonal cellsDiag := by
  calc (cellsMatrixScaled c)ᴴ * (c • g34b_hGram) * cellsMatrixScaled c =
      cellsSplitᴴ * ((cellsHypScale c)ᴴ * (c • (cellsScaleᴴ *
        (cellsShearᴴ * g34b_hGram * cellsShear) * cellsScale)) * cellsHypScale c) *
        cellsSplit := by
        simp only [cellsMatrixScaled, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_smul,
          Matrix.smul_mul]
    _ = diagonal cellsDiag := by
        rw [cellsShear_form, cellsScale_form, cellsHypScale_form c hc hs, cellsSplit_form]

set_option maxHeartbeats 400000 in
/-- Read through `cellsMatrix`, the cells' Hermitian form is the diagonal form of the period
model.
Source: `form_mulVec`, `cellsMatrix_form`, `diagForm_apply`. -/
theorem cellsForm_cellsMatrix (v w : Idx → 𝕂) :
    cellsForm (cellsMatrix *ᵥ v) (cellsMatrix *ᵥ w) = diagForm (weil_model_diagonal 3 1) v w := by
  rw [cellsForm_apply, form_mulVec, cellsMatrix_form, diagForm_apply]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, cellsDiag, mul_assoc]

set_option maxHeartbeats 400000 in
/-- Determinants of `cellsMatrix_form`: `det (ϑ S) · N(det cellsMatrix) = 1`, with
`N(z) = z̄ z`. So the determinant class of the cells' form in `ℚˣ / N(Kˣ)` is `1`.
Source: `cellsMatrix_form`, `Matrix.det_conjTranspose`. -/
theorem cellsMatrix_det_norm :
    det g34b_hGram * (star (det cellsMatrix) * det cellsMatrix) = 1 := by
  have h := congrArg det cellsMatrix_form
  rw [det_mul, det_mul, det_conjTranspose, det_diagonal] at h
  have hd : ∏ i, cellsDiag i = 1 := by
    norm_num [cellsDiag, weil_model_diagonal, Fintype.prod_sum_type, Fin.prod_univ_four]
  rw [hd] at h
  linear_combination h

set_option maxHeartbeats 400000 in
theorem cellsMatrix_injective : Function.Injective (Matrix.toLin' cellsMatrix) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  rw [Matrix.toLin'_apply] at hv
  apply (diagForm_nondegenerate (a := -3) (b := 0) (weil_model_diagonal_ne 3 1 (by norm_num))).1 v
  intro w
  rw [← cellsForm_cellsMatrix, hv, map_zero, LinearMap.zero_apply]

set_option maxHeartbeats 400000 in
/-- The explicit coordinate change of the cells as a `K`-linear equivalence of `K⁸`.
Source: `cellsMatrix`, `cellsMatrix_injective`. -/
def cellsEquiv : (Idx → 𝕂) ≃ₗ[𝕂] (Idx → 𝕂) :=
  LinearEquiv.ofInjectiveEndo (Matrix.toLin' cellsMatrix) cellsMatrix_injective

theorem cellsEquiv_apply (v : Idx → 𝕂) : cellsEquiv v = cellsMatrix *ᵥ v := by
  simp [cellsEquiv, Matrix.toLin'_apply]

/-! ### The model coordinates -/

/-- The period-model fibre at `seed`: the fibre underlying the retained rational marking.
Source: `weil_period_fibre`; `retainedSeedFibre`. -/
abbrev modelFibre (seed : wtr_Domain 4) : wtr_Variety 4 :=
  weil_period_fibre 3 1 (by norm_num) seed

set_option maxHeartbeats 400000 in
/-- The model fibre is a member of the model class `(-1)⁴ · 1 = 1`.
Source: `weil_period_member`. -/
theorem modelFibre_member (seed : wtr_Domain 4) :
    wtr_IsMember (3 + 1) (((-1 : ℚˣ) ^ (3 + 1) * 1 : ℚˣ) : ℚˣ ⧸ normSubgroup 𝕂)
      (modelFibre seed) :=
  weil_period_member 3 1 (by simp) seed

-- choice-def: Landherr's classification gives only the existence of a diagonal marking; the
-- chosen one is characterised by `modelMarking_spec` and enters only through it.
set_option maxHeartbeats 400000 in
/-- A diagonal marking of the model fibre: a `K`-linear equivalence carrying its Hermitian form
to `diag(1, 1, 1, 1, -1, -1, -1, -1)`. Chosen from Landherr's classification.
Source: `weil_member_model_marking`. -/
def modelMarking (seed : wtr_Domain 4) : b60c_V (modelFibre seed) ≃ₗ[𝕂] (Idx → 𝕂) :=
  Classical.choose (weil_member_model_marking 3 1 (by simp) (modelFibre seed)
    (modelFibre_member seed))

set_option maxHeartbeats 400000 in
theorem modelMarking_spec (seed : wtr_Domain 4) (x y : b60c_V (modelFibre seed)) :
    diagForm (weil_model_diagonal 3 1) (modelMarking seed x) (modelMarking seed y) =
      weil_member_hermitian (modelFibre seed) (modelFibre_member seed).polarized x y :=
  Classical.choose_spec (weil_member_model_marking 3 1 (by simp) (modelFibre seed)
    (modelFibre_member seed)) x y

set_option maxHeartbeats 400000 in
/-- `K`-linear model coordinates: the diagonal marking followed by `cellsEquiv⁻¹`… read
forwards, `modelMarking` then `cellsEquiv`.
Source: `modelMarking`, `cellsEquiv`. -/
def modelCoordsK (seed : wtr_Domain 4) : b60c_V (modelFibre seed) ≃ₗ[𝕂] (Idx → 𝕂) :=
  (modelMarking seed).trans cellsEquiv

set_option maxHeartbeats 400000 in
/-- Characterisation of `modelCoordsK`: it carries the model's Hermitian form to the cells'
Hermitian form `ūᵀ (ϑ S) v`.
Source: `modelMarking_spec`, `cellsForm_cellsMatrix`. -/
theorem modelCoordsK_hermitian (seed : wtr_Domain 4) (x y : b60c_V (modelFibre seed)) :
    cellsForm (modelCoordsK seed x) (modelCoordsK seed y) =
      weil_member_hermitian (modelFibre seed) (modelFibre_member seed).polarized x y := by
  change cellsForm (cellsEquiv (modelMarking seed x)) (cellsEquiv (modelMarking seed y)) = _
  rw [cellsEquiv_apply, cellsEquiv_apply, cellsForm_cellsMatrix]
  exact modelMarking_spec seed x y

set_option maxHeartbeats 400000 in
/-- Rational model coordinates `HQ (Model seed) ≃ K⁸`.
Source: `modelCoordsK`, `WithJ.equiv`. -/
def modelCoords (seed : wtr_Domain 4) : HQ (modelFibre seed).X 1 ≃ₗ[ℚ] (Idx → 𝕂) :=
  (WithJ.equiv (b60c_J (modelFibre seed))).symm.trans ((modelCoordsK seed).restrictScalars ℚ)

set_option maxHeartbeats 400000 in
/-- The model coordinates carry the quadratic action to multiplication by `ϑ = √-3`.
Source: `equiv_omega_smul` and the `K`-linearity of `modelCoordsK`. -/
theorem modelCoords_J (seed : wtr_Domain 4) (x : HQ (modelFibre seed).X 1) :
    modelCoords seed ((modelFibre seed).W.J x) =
      (QuadraticAlgebra.omega : 𝕂) • modelCoords seed x := by
  have hw : (WithJ.equiv (b60c_J (modelFibre seed))).symm ((modelFibre seed).W.J x) =
      (QuadraticAlgebra.omega : 𝕂) • (WithJ.equiv (b60c_J (modelFibre seed))).symm x := by
    apply (WithJ.equiv (b60c_J (modelFibre seed))).injective
    rw [equiv_omega_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  change modelCoordsK seed ((WithJ.equiv (b60c_J (modelFibre seed))).symm
      ((modelFibre seed).W.J x)) =
    (QuadraticAlgebra.omega : 𝕂) •
      modelCoordsK seed ((WithJ.equiv (b60c_J (modelFibre seed))).symm x)
  rw [hw, map_smul]

set_option maxHeartbeats 400000 in
/-- The model coordinates carry the model polarization form to the `ϑ`-coefficient of the cells'
Hermitian form.
Source: `modelCoordsK_hermitian`, `im_weilHermitian`. -/
theorem modelCoords_form (seed : wtr_Domain 4) (x y : HQ (modelFibre seed).X 1) :
    polarizationForm (torusCohomology_cupProductOf (modelFibre seed).X)
        (modelFibre_member seed).polarized.nondegenerate x y =
      (cellsForm (modelCoords seed x) (modelCoords seed y)).im :=
  (congrArg QuadraticAlgebra.im (modelCoordsK_hermitian seed
    ((WithJ.equiv (b60c_J (modelFibre seed))).symm x)
    ((WithJ.equiv (b60c_J (modelFibre seed))).symm y))).symm

#print axioms cellsC_skew
#print axioms cellsMatrix_form
#print axioms cellsForm_cellsMatrix
#print axioms cellsMatrix_det_norm
#print axioms cellsMatrixScaled_form
#print axioms cellsEquiv
#print axioms modelCoordsK_hermitian
#print axioms modelCoords
#print axioms modelCoords_J
#print axioms modelCoords_form

end HodgeLean.Foundations.Program.G34Native.G34ModelCoordinates
