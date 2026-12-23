module

public import HodgeLean.Foundations.Library.Hilbert.EulerDimension

@[expose] public section

/-! # Dimension induction for the native Euler polynomial

Checked: the Euler-polynomial identification is assembled by dimension induction
and backward propagation from individual Serre vanishing.
Open: the geometric hyperplane comparison used by the assembly.
-/
noncomputable section
open MvPolynomial ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- The numerical difference of the ambient and ideal Euler characteristics. -/
def nativeQuotientEuler (n : ℕ) (I : SaturatedIdeal n) (d : ℕ) : ℚ :=
  nativeCechEuler ((GradedModule.free ℂ n).shift (d : ℤ)) -
    nativeCechEuler ((idealCechModule n I.ideal).shift (d : ℤ))

/-- Checked: the numerical quotient Euler characteristic is the coordinate
Hilbert function plus its native positive-cohomology correction.
Source: Hartshorne II.5 and III.5, equations and Euler characteristic. -/
theorem nativeQuotientEuler_eq_correction (n d : ℕ) (I : SaturatedIdeal n) :
    nativeQuotientEuler n I d = (quotientHilbertFunction n I.ideal d : ℚ) +
      ∑ j ∈ Finset.range n, (-1 : ℚ) ^ j *
        (Module.finrank ℂ (GradedModule.H
          ((idealCechModule n I.ideal).shift (d : ℤ)) (j + 1)) : ℚ) := by
  cases n with
  | zero =>
    rw [Finset.sum_range_zero, add_zero]
    exact point_nativeEuler_defect I d
  | succ n =>
    unfold nativeQuotientEuler
    rw [free_nativeEuler_eq_forms]
    exact native_euler_defect_eq_hilbert_correction (n + 1) d I (by omega)

/-- Checked: dimension induction identifies the native quotient Euler
characteristic with the eventual Hilbert polynomial in every natural degree.
The geometric input is native_hyperplane_saturation_comparison_aux.
Source: Hartshorne III.5, Hilbert polynomial and Euler characteristic;
Nitsure §2, regular-hyperplane induction. -/
theorem nativeQuotientEuler_eq_polynomial (n : ℕ) (I : SaturatedIdeal n)
    (P : Polynomial ℚ)
    (hP : ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) :
    ∀ d : ℕ, nativeQuotientEuler n I d = P.eval (d : ℚ) := by
  induction n generalizing P with
  | zero =>
    intro d
    rw [nativeQuotientEuler_eq_correction, Finset.sum_range_zero, add_zero]
    exact (uniform_generation_zero P I hP).2 d
  | succ n ih =>
    obtain ⟨v, hv, hreg⟩ := exists_regular_hyperplane_coefficients (n + 1) I
    obtain ⟨J, hJ, hcomp⟩ :=
      native_hyperplane_saturation_comparison_aux n I v hv hreg P hP
    have hJpoly := ih J (P - P.comp (Polynomial.X - 1)) hJ
    have hdiff : ∀ d : ℕ,
        nativeQuotientEuler (n + 1) I (d + 1) - nativeQuotientEuler (n + 1) I d =
          P.eval ((d + 1 : ℕ) : ℚ) - P.eval (d : ℚ) := by
      intro d
      have hI := ideal_nativeEuler_difference I v hv hreg J hcomp d
      have hU := free_nativeEuler_difference n v hv d
      have h := hJpoly (d + 1)
      dsimp only [nativeQuotientEuler] at h ⊢
      simp only [Polynomial.eval_sub, Polynomial.eval_comp,
        Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right] at h
      simp only [Nat.cast_add, Nat.cast_one] at hI hU ⊢
      linarith
    let f := fun d : ℕ => nativeQuotientEuler (n + 1) I d - P.eval (d : ℚ)
    have hstep : ∀ d, f (d + 1) = f d := by
      intro d
      dsimp only [f]
      linarith [hdiff d]
    have hconst : ∀ d, f d = f 0 := by
      intro d
      induction d with
      | zero => rfl
      | succ d hd => exact (hstep d).trans hd
    obtain ⟨b, hb⟩ := native_ideal_euler_polynomial_eventually (n + 1) I P hP
    have hzero : f b = 0 := by
      dsimp only [f]
      rw [nativeQuotientEuler_eq_correction, ← hb b le_rfl, sub_self]
    intro d
    have h := (hconst d).trans ((hconst b).symm.trans hzero)
    exact sub_eq_zero.mp h

#print axioms nativeQuotientEuler
#print axioms nativeQuotientEuler_eq_correction
#print axioms nativeQuotientEuler_eq_polynomial
end HodgeLean.Foundations.Library.Hilbert
