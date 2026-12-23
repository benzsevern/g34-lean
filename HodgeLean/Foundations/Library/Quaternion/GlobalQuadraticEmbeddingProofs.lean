module

public import HodgeLean.Foundations.MeyerRationalS3
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Quaternion
import HodgeLean.Foundations.Library.Quaternion.LocalSplit
import HodgeLean.Foundations.Library.Quaternion.PadicPureNorm
import HodgeLean.Foundations.Library.Quaternion.QuadraticEmbedding
import HodgeLean.Foundations.MeyerRationalS9

public section

open scoped Quaternion TensorProduct
open HodgeLean.Foundations.MeyerRational (binaryNormSymbol binaryNormSymbol_real
  binaryNormSymbol_eq_neg_one_iff binaryNormSymbol_eq_one_iff_ternary
  real_diagonal_zero_of_signs ternary_rep_local_global ternary_rep_of_four)

namespace HodgeLean.Foundations.Library.Quaternion.GlobalQuadraticEmbeddingProofs

/-- A rational pure norm representation of `-d` keeps `d` nonsquare wherever the symbol is
`-1`. If `d = s²`, the quaternion `s + xi + yj + zk` has reduced norm zero, and the product
of the binary norms of its two halves gives a nonzero ternary null vector. -/
private theorem not_isSquare_of_pure_norm (K : Type*) [Field K] [CharZero K]
    {a b d x y z : ℚ} (ha : a ≠ 0) (hd : d ≠ 0)
    (h : -a * x ^ 2 + -b * y ^ 2 + a * b * z ^ 2 = -d)
    (hsymbol : binaryNormSymbol K (a : K) (b : K) = -1) : ¬ IsSquare (d : K) := by
  rintro ⟨s, hs⟩
  have hs₀ : s ≠ 0 := by
    rintro rfl
    exact hd (Rat.cast_eq_zero.mp (hs.trans (mul_zero 0)))
  have hK : -(a : K) * (x : K) ^ 2 + -(b : K) * (y : K) ^ 2 + (a : K) * b * (z : K) ^ 2 =
      -(d : K) := by
    exact_mod_cast congrArg (fun q : ℚ => (q : K)) h
  apply (binaryNormSymbol_eq_neg_one_iff _ _).mp hsymbol
  rw [binaryNormSymbol_eq_one_iff_ternary _ _ (Rat.cast_ne_zero.mpr ha)]
  by_cases hn : (y : K) ^ 2 - a * (z : K) ^ 2 = 0
  · exact ⟨s, x, 0, Or.inl hs₀, by linear_combination hK - hs + b * hn⟩
  · exact ⟨s * y + a * x * z, s * z + x * y, y ^ 2 - a * z ^ 2, Or.inr (Or.inr hn),
      by linear_combination ((y : K) ^ 2 - a * (z : K) ^ 2) * (hK - hs)⟩

/-- Over `ℝ` the form with coefficients `-a`, `-b`, `ab`, `d` always has a positive
coefficient. The real clause supplies a negative one, so the pure norm represents `-d`. -/
private theorem real_pure_norm_represents {a b d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hreal : binaryNormSymbol ℝ a b = -1 → ¬ IsSquare d) :
    ∃ x y z : ℝ, -a * x ^ 2 + -b * y ^ 2 + a * b * z ^ 2 = -d := by
  apply ternary_rep_of_four (-a) (-b) (a * b) (-d) (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
    (mul_ne_zero ha hb)
  apply real_diagonal_zero_of_signs
  · rcases lt_or_gt_of_ne ha with ha' | ha'
    · exact ⟨0, neg_pos.mpr ha'⟩
    · rcases lt_or_gt_of_ne hb with hb' | hb'
      · exact ⟨1, neg_pos.mpr hb'⟩
      · exact ⟨2, mul_pos ha' hb'⟩
  · by_cases hab : a < 0 ∧ b < 0
    · have hsymbol : binaryNormSymbol ℝ a b = -1 := by
        simp only [binaryNormSymbol_real a b ha hb, hab, and_self, ↓reduceIte]
      have hd : d < 0 := lt_of_not_ge fun h => hreal hsymbol (Real.isSquare_iff.mpr h)
      refine ⟨3, ?_⟩
      change - -d < 0
      rwa [neg_neg]
    · rcases not_and_or.mp hab with h | h
      · exact ⟨0, neg_neg_of_pos (lt_of_le_of_ne (not_lt.mp h) ha.symm)⟩
      · exact ⟨1, neg_neg_of_pos (lt_of_le_of_ne (not_lt.mp h) hb.symm)⟩

/-- At a finite place the criterion at symbol `-1` gives the disjunction used for the
`p`-adic pure norm: either the algebra splits or the parameter is nonsquare. -/
private theorem split_or_not_isSquare (p : ℕ) [Fact p.Prime] {a b d : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hfinite : binaryNormSymbol ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) = -1 → ¬ IsSquare (d : ℚ_[p])) :
    (∃ q : ℚ_[p] ⊗[ℚ] ℍ[ℚ, a, 0, b], q ≠ 0 ∧ ¬ IsUnit q) ∨ ¬ IsSquare (d : ℚ_[p]) := by
  by_cases hs : binaryNormSymbol ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) = 1
  · exact Or.inl ((quaternion_local_split_iff_symbol p a b ha hb).mpr hs)
  · exact Or.inr (hfinite ((binaryNormSymbol_eq_neg_one_iff _ _).mpr hs))

theorem quaternion_embeds_quadratic_iff_aux {a b d : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : ¬ IsSquare d) :
    Nonempty (QuadraticAlgebra ℚ d 0 →ₐ[ℚ] ℍ[ℚ, a, 0, b]) ↔
      (binaryNormSymbol ℝ (a : ℝ) (b : ℝ) = -1 → ¬ IsSquare (d : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        binaryNormSymbol ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) = -1 → ¬ IsSquare (d : ℚ_[p])) := by
  have hd₀ : d ≠ 0 := fun h => hd (h ▸ IsSquare.zero)
  rw [quadratic_embeds_iff_pure_norm_represents hd]
  constructor
  · rintro ⟨x, y, z, h⟩
    exact ⟨not_isSquare_of_pure_norm ℝ ha hd₀ h,
      fun p _ => not_isSquare_of_pure_norm ℚ_[p] ha hd₀ h⟩
  · rintro ⟨hreal, hfinite⟩
    apply ternary_rep_local_global (-a) (-b) (a * b) (-d) (neg_ne_zero.mpr ha)
      (neg_ne_zero.mpr hb) (mul_ne_zero ha hb) (neg_ne_zero.mpr hd₀)
    · simpa only [Rat.cast_neg, Rat.cast_mul] using
        real_pure_norm_represents (Rat.cast_ne_zero.mpr ha) (Rat.cast_ne_zero.mpr hb) hreal
    · intro p _
      simpa only [Rat.cast_neg, Rat.cast_mul] using
        padic_pure_norm_represents p a b d ha hb (split_or_not_isSquare p ha hb (hfinite p))

#print axioms quaternion_embeds_quadratic_iff_aux

end HodgeLean.Foundations.Library.Quaternion.GlobalQuadraticEmbeddingProofs
