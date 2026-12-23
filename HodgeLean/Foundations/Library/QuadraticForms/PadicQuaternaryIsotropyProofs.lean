module

public import HodgeLean.Foundations.Library.QuadraticForms.PadicHilbertSymbol
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import HodgeLean.Foundations.MeyerRationalS6

/-! # Quaternary isotropy over p-adic fields: norm comparison and diagonalization -/

public section

namespace HodgeLean.Foundations.Library.QuadraticForms.PadicQuaternaryIsotropyProofs

open HodgeLean.Foundations.MeyerRational

/-- The symbol takes only the values `1` and `-1`. -/
private theorem binaryNormSymbol_eq_one_or_neg_one {K : Type*} [Field K] (a b : K) :
    binaryNormSymbol K a b = 1 ∨ binaryNormSymbol K a b = -1 :=
  sq_eq_one_iff.mp (binaryNormSymbol_sq a b)

/-- If `A * B` is not a square, some `z` is a norm for `A` while `z * μ` is a norm for `B`. -/
private theorem exists_common_norm (p : ℕ) [Fact p.Prime] (A B μ : ℚ_[p])
    (hA : A ≠ 0) (hB : B ≠ 0) (hμ : μ ≠ 0) (hAB : ¬ IsSquare (A * B)) :
    ∃ z : ℚ_[p], z ≠ 0 ∧ binaryNormSymbol ℚ_[p] A z = 1 ∧
      binaryNormSymbol ℚ_[p] B (z * μ) = 1 := by
  obtain ⟨c, hc, hsep⟩ := binaryNormSymbol_padic_exists_neg_one_of_not_isSquare p (A * B) hAB
  rw [binaryNormSymbol_symm _ _ (mul_ne_zero hA hB) hc,
    binaryNormSymbol_padic_mul_right p c A B hc hA hB,
    binaryNormSymbol_symm c A hc hA, binaryNormSymbol_symm c B hc hB] at hsep
  have hmul (x y z : ℚ_[p]) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :=
    binaryNormSymbol_padic_mul_right p x y z hx hy hz
  rcases binaryNormSymbol_eq_one_or_neg_one B μ with hBμ | hBμ
  · exact ⟨1, one_ne_zero, binaryNormSymbol_one_right A, by rwa [one_mul]⟩
  rcases binaryNormSymbol_eq_one_or_neg_one A c with hAc | hAc
  · have hBc : binaryNormSymbol ℚ_[p] B c = -1 := by rwa [hAc, one_mul] at hsep
    exact ⟨c, hc, hAc, by rw [hmul B c μ hB hc hμ, hBc, hBμ]; norm_num⟩
  · have hBc : binaryNormSymbol ℚ_[p] B c = 1 := by
      rw [hAc] at hsep
      linarith
    rcases binaryNormSymbol_eq_one_or_neg_one A μ with hAμ | hAμ
    · exact ⟨μ, hμ, hAμ, by rw [hmul B μ μ hB hμ hμ, hBμ]; norm_num⟩
    · refine ⟨μ * c, mul_ne_zero hμ hc, ?_, ?_⟩
      · rw [hmul A μ c hA hμ hc, hAμ, hAc]; norm_num
      · rw [hmul B (μ * c) μ hB (mul_ne_zero hμ hc) hμ, hmul B μ c hB hμ hc, hBμ, hBc]; norm_num

/-- A diagonal quaternary form with nonsquare coefficient product has a nonzero zero. -/
private theorem diagonal_four_isotropic (p : ℕ) [Fact p.Prime] (r s t u : ℚ_[p])
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (h : ¬ IsSquare (r * s * t * u)) :
    ∃ v : Fin 4 → ℚ_[p], v ≠ 0 ∧
      r * v 0 ^ 2 + s * v 1 ^ 2 + t * v 2 ^ 2 + u * v 3 ^ 2 = 0 := by
  have hAB : ¬ IsSquare ((-s / r) * (-(-u) / (-t))) := by
    rintro ⟨w, hw⟩
    refine h ⟨w * (r * t), ?_⟩
    field_simp at hw
    linear_combination (r * t) * hw
  obtain ⟨z, hz, hAz, hBz⟩ := exists_common_norm p (-s / r) (-(-u) / (-t)) (r / (-t))
    (div_ne_zero (neg_ne_zero.mpr hs) hr)
    (div_ne_zero (neg_ne_zero.mpr (neg_ne_zero.mpr hu)) (neg_ne_zero.mpr ht))
    (div_ne_zero hr (neg_ne_zero.mpr ht)) hAB
  obtain ⟨x, y, hxy⟩ := (binary_rep_iff_norm r s (r * z) hr).mpr
    (by rwa [mul_div_cancel_left₀ z hr])
  obtain ⟨x', y', hxy'⟩ := (binary_rep_iff_norm (-t) (-u) (r * z) (neg_ne_zero.mpr ht)).mpr
    (by rwa [mul_comm r z, mul_div_assoc])
  refine ⟨![x, y, x', y'], fun hv => ?_, ?_⟩
  · have hx : x = 0 := congrFun hv 0
    have hy : y = 0 := congrFun hv 1
    rw [hx, hy] at hxy
    exact mul_ne_zero hr hz (by linear_combination -hxy)
  · change r * x ^ 2 + s * y ^ 2 + t * x' ^ 2 + u * y' ^ 2 = 0
    linear_combination hxy - hxy'

/-- The discriminant of a weighted sum of squares in the coordinate basis. -/
private theorem discr_weightedSumSquares {K : Type*} [Field K] [Invertible (2 : K)]
    (w : Fin 4 → Kˣ) :
    QuadraticForm.discr (Pi.basisFun K (Fin 4)) (QuadraticMap.weightedSumSquares K w) =
      ∏ i, (w i : K) := by
  let m : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal fun i => (w i : K)
  have hm (x y : Fin 4 → K) :
      Matrix.toLinearMap₂' K m x y = Matrix.toLinearMap₂' K m y x := by
    simp only [m, Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hq : QuadraticMap.weightedSumSquares K w = m.toQuadraticForm' := by
    ext x
    simp only [m, QuadraticMap.weightedSumSquares_apply, Matrix.toQuadraticForm',
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply', dotProduct,
      Matrix.mulVec_diagonal, Units.smul_def, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hq, QuadraticForm.discr_eq_discr', QuadraticForm.discr', QuadraticForm.toMatrix',
    Matrix.toQuadraticForm', QuadraticMap.associated_left_inverse K hm,
    LinearMap.toMatrix'_toLinearMap₂', Matrix.det_diagonal]

theorem padic_quaternary_isotropic_of_nonsquare_disc_aux
    (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (q : QuadraticForm ℚ_[p] V) (basis : Module.Basis (Fin 4) ℚ_[p] V)
    (hdisc : ¬ IsSquare (q.discr basis)) :
    ∃ v : V, v ≠ 0 ∧ q v = 0 := by
  have : FiniteDimensional ℚ_[p] V := basis.finiteDimensional_of_finite
  have hfin : Module.finrank ℚ_[p] V = 4 := by
    rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]
  have hsep : (QuadraticMap.associated (R := ℚ_[p]) q).SeparatingLeft :=
    LinearMap.separatingLeft_of_det_ne_zero basis fun h0 =>
      hdisc ((show q.discr basis = 0 from h0) ▸ IsSquare.zero)
  have hdiag := q.equivalent_weightedSumSquares_units_of_nondegenerate' hsep
  rw [hfin] at hdiag
  obtain ⟨w, ⟨E⟩⟩ := hdiag
  have hcomp : (QuadraticMap.weightedSumSquares ℚ_[p] w).comp
      (E.toLinearEquiv : V →ₗ[ℚ_[p]] (Fin 4 → ℚ_[p])) = q := by
    ext v
    exact E.map_app v
  have hprod : ¬ IsSquare ((w 0 : ℚ_[p]) * w 1 * w 2 * w 3) := by
    intro hsq
    apply hdisc
    rw [← hcomp, QuadraticForm.discr_comp (Pi.basisFun ℚ_[p] (Fin 4)),
      discr_weightedSumSquares w, Fin.prod_univ_four]
    exact (IsSquare.mul_self _).mul hsq
  obtain ⟨x, hx, hzero⟩ := diagonal_four_isotropic p (w 0) (w 1) (w 2) (w 3)
    (w 0).ne_zero (w 1).ne_zero (w 2).ne_zero (w 3).ne_zero hprod
  refine ⟨E.symm x, fun h => hx ?_, ?_⟩
  · have := congrArg E h
    rwa [E.apply_symm_apply, map_zero] at this
  · rw [E.symm.map_app, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
    simp only [Units.smul_def, smul_eq_mul]
    linear_combination hzero

end HodgeLean.Foundations.Library.QuadraticForms.PadicQuaternaryIsotropyProofs
