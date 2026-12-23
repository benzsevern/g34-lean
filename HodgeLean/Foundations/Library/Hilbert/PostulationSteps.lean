module

public import HodgeLean.Foundations.Library.Hilbert.EulerPolynomial
public import HodgeLean.Foundations.Library.Hilbert.RegularityMultiplication
public import HodgeLean.Foundations.Library.Hilbert.HilbertData

@[expose] public section

/-! # The Euler-characteristic step for postulation

Checked: dimension induction identifies native ideal cohomology with the
coordinate Hilbert polynomial, retaining all positive correction terms.
Open: the hyperplane saturation comparison used by that induction.
-/
noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: the Hilbert polynomial is the native Euler characteristic, after
subtracting the ideal from the ambient polynomial. Saturation identifies the
H⁰ term with equations; the remaining terms are actual finite cohomology spaces.
Source: Hartshorne III.5, Theorem 5.2 and the Euler characteristic of twists;
Nitsure §2, proof of Theorem 2.3. -/
theorem native_ideal_euler_polynomial_aux (n : ℕ) (I : SaturatedIdeal n)
    (P : Polynomial ℚ)
    (hP : ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) (d : ℕ) :
    P.eval (d : ℚ) = (quotientHilbertFunction n I.ideal d : ℚ) +
      ∑ j ∈ Finset.range n, (-1 : ℚ) ^ j *
        (Module.finrank ℂ (GradedModule.H
          ((idealCechModule n I.ideal).shift (d : ℤ)) (j + 1)) : ℚ) := by
  rw [← nativeQuotientEuler_eq_correction]
  exact (nativeQuotientEuler_eq_polynomial n I P hP d).symm

#print axioms native_ideal_euler_polynomial_aux
end HodgeLean.Foundations.Library.Hilbert
