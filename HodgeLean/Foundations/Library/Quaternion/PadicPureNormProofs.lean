module

public import Mathlib.Algebra.Quaternion
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.TensorProduct.Basic
import HodgeLean.Foundations.Library.QuadraticForms.PadicQuaternaryIsotropy
import all HodgeLean.Foundations.Library.QuadraticForms.PadicQuaternaryIsotropyProofs
import HodgeLean.Foundations.Library.Quaternion.LocalSplit
import HodgeLean.Foundations.MeyerRationalS8

public section

open scoped BigOperators Quaternion TensorProduct
open HodgeLean.Foundations.MeyerRational

namespace HodgeLean.Foundations.Library.Quaternion.PadicPureNormProofs

/-- A ternary null vector from the split criterion makes the pure norm universal. -/
private theorem pure_norm_of_split_ternary {K : Type*} [Field K] [CharZero K]
    (a b t : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ u ^ 2 - a * v ^ 2 = b * w ^ 2) :
    ∃ x y z : K, -a * x ^ 2 + -b * y ^ 2 + a * b * z ^ 2 = t := by
  obtain ⟨u, v, w, hne, hzero⟩ := h
  let coeff : Fin 3 → K := ![-a, -b, a * b]
  let vec : Fin 3 → K := ![b * w, a * v, u]
  have hcoeff (i : Fin 3) : coeff i ≠ 0 := by
    fin_cases i
    · exact neg_ne_zero.mpr ha
    · exact neg_ne_zero.mpr hb
    · exact mul_ne_zero ha hb
  have hvec : vec ≠ 0 := by
    intro hz
    have hw : b * w = 0 := congrFun hz 0
    have hv : a * v = 0 := congrFun hz 1
    have hu : u = 0 := congrFun hz 2
    exact hne.elim (fun h => h hu) fun h => h.elim
      (fun h => mul_ne_zero ha h hv) (fun h => mul_ne_zero hb h hw)
  have hform : ∑ i, coeff i * vec i ^ 2 = 0 := by
    rw [Fin.sum_univ_three]
    change -a * (b * w) ^ 2 + -b * (a * v) ^ 2 + a * b * u ^ 2 = 0
    linear_combination (a * b) * hzero
  obtain ⟨v, hv⟩ := diagonal_universal_of_zero coeff hcoeff vec hvec hform t
  rw [Fin.sum_univ_three] at hv
  exact ⟨v 0, v 1, v 2, hv⟩

/-- For a nonsquare parameter, the pure norm with a fourth coefficient `d`
has nonsquare discriminant. Its isotropy gives the required representation. -/
private theorem pure_norm_of_nonsquare (p : ℕ) [Fact p.Prime] (a b d : ℚ_[p])
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : ¬ IsSquare d) :
    ∃ x y z : ℚ_[p], -a * x ^ 2 + -b * y ^ 2 + a * b * z ^ 2 = -d := by
  have hab := mul_ne_zero ha hb
  let coeff : Fin 4 → ℚ_[p] := ![-a, -b, a * b, d]
  have hcoeff (i : Fin 4) : coeff i ≠ 0 := by
    fin_cases i
    · exact neg_ne_zero.mpr ha
    · exact neg_ne_zero.mpr hb
    · exact hab
    · change d ≠ 0
      exact fun h => hd (h ▸ IsSquare.zero)
  let weights (i : Fin 4) : ℚ_[p]ˣ := Units.mk0 (coeff i) (hcoeff i)
  let q : QuadraticForm ℚ_[p] (Fin 4 → ℚ_[p]) := QuadraticMap.weightedSumSquares ℚ_[p] weights
  have hdisc : ¬ IsSquare (q.discr (Pi.basisFun ℚ_[p] (Fin 4))) := by
    change ¬ IsSquare (QuadraticForm.discr (Pi.basisFun ℚ_[p] (Fin 4))
      (QuadraticMap.weightedSumSquares ℚ_[p] weights))
    rw [QuadraticForms.PadicQuaternaryIsotropyProofs.discr_weightedSumSquares,
      Fin.prod_univ_four]
    change ¬ IsSquare (-a * -b * (a * b) * d)
    rw [show -a * -b * (a * b) * d = (a * b * (a * b)) * d by ring]
    intro hsquare
    apply hd
    simpa only [mul_div_cancel_left₀ d (mul_ne_zero hab hab)] using
      hsquare.div (IsSquare.mul_self (a * b))
  obtain ⟨v, hv, hzero⟩ := QuadraticForms.padic_quaternary_isotropic_of_nonsquare_disc p q
    (Pi.basisFun ℚ_[p] (Fin 4)) hdisc
  apply ternary_rep_of_four (-a) (-b) (a * b) (-d) (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb) hab
  refine ⟨v, hv, ?_⟩
  simp only [q, QuadraticMap.weightedSumSquares_apply, weights, Units.smul_def, Units.val_mk0,
    smul_eq_mul] at hzero
  simpa only [coeff, neg_neg, pow_two] using hzero

theorem padic_pure_norm_represents_aux (p : ℕ) [Fact p.Prime] (a b d : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hlocal : (∃ q : ℚ_[p] ⊗[ℚ] ℍ[ℚ, a, 0, b], q ≠ 0 ∧ ¬ IsUnit q) ∨
      ¬ IsSquare (d : ℚ_[p])) :
    ∃ x y z : ℚ_[p],
      -(a : ℚ_[p]) * x ^ 2 + -(b : ℚ_[p]) * y ^ 2 + (a : ℚ_[p]) * b * z ^ 2 = -(d : ℚ_[p]) := by
  have ha' : (a : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr ha
  have hb' : (b : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hb
  rcases hlocal with hsplit | hnonsquare
  · have hsymbol := (quaternion_local_split_iff_symbol p a b ha hb).mp hsplit
    exact pure_norm_of_split_ternary _ _ _ ha' hb'
      ((binaryNormSymbol_eq_one_iff_ternary _ _ ha').mp hsymbol)
  · exact pure_norm_of_nonsquare p _ _ _ ha' hb' hnonsquare

#print axioms padic_pure_norm_represents_aux

end HodgeLean.Foundations.Library.Quaternion.PadicPureNormProofs
