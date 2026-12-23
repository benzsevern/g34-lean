module

public import HodgeLean.Foundations.Library.Hilbert.GenericHyperplane
public import HodgeLean.Foundations.Library.Hilbert.FirstHyperplaneNormalization
public import HodgeLean.Foundations.Library.Hilbert.CoordinateHyperplaneRanks
public import HodgeLean.Foundations.Library.Hilbert.CechCoordinateCohomology
public import HodgeLean.Foundations.Library.Hilbert.CoordinateIdealCohomology
public import HodgeLean.Foundations.Library.Hilbert.RegularitySteps
public import HodgeLean.Foundations.Library.Hilbert.OrderedHyperplaneCohomology

@[expose] public section

/-! # Saturating a regular hyperplane restriction

Checked: the saturated lower-dimensional ideal and its Hilbert polynomial.
Checked: the native cohomology comparison for every selected nonzero pivot.
The non-saturated quotient is retained on the left of every comparison.
-/
noncomputable section
open MvPolynomial ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: identify the ideal restricted to a regular hyperplane with the sheaf
of the saturated ideal in the lower-dimensional projective space. The Hilbert
polynomial is the backward difference; the equivalences are for every twist
and cohomological degree, including H⁰. Saturation does not identify graded
pieces in low degrees, and no such identification is asserted here.
Source: Hartshorne II.5, Proposition 5.12 and the homogeneous ideal/sheaf
correspondence; Nitsure §2, proof of Theorem 2.3; Mumford, Lecture 14.
The algebraic injection is idealHyperplaneMap_injective; a suitable equation
is supplied by exists_regular_nonzero_linearForm. -/
theorem native_hyperplane_saturation_comparison_aux (n : ℕ)
    (I : SaturatedIdeal (n + 1)) (v : Fin (n + 1 + 1) → ℂ) (hv : v ≠ 0)
    (hregular : ∀ a : MvPolynomial (Fin (n + 1 + 1)) ℂ,
      a * (∑ j, v j • X j) ∈ I.ideal → a ∈ I.ideal)
    (P : Polynomial ℚ)
    (hP : ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (quotientHilbertFunction (n + 1) I.ideal d : ℚ) = P.eval (d : ℚ)) :
    ∃ J : SaturatedIdeal n,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction n J.ideal d : ℚ) =
          (P - P.comp (Polynomial.X - 1)).eval (d : ℚ)) ∧
      ∀ (t : ℤ) (i : ℕ), Nonempty
        (GradedModule.H ((linearHyperplane (idealCechModule (n + 1) I.ideal) v).shift t) i
          ≃ₗ[ℂ] GradedModule.H ((idealCechModule n J.ideal).shift t) i) := by
  classical
  by_cases hcoord : v = Pi.single 0 1
  · subst v
    have hl : (∑ j, (Pi.single 0 1 : Fin (n + 1 + 1) → ℂ) j • (X j : MvPolynomial (Fin (n + 1 + 1)) ℂ)) = X 0 := by
      rw [Finset.sum_eq_single (0 : Fin (n + 1 + 1))]
      · rw [Pi.single_eq_same, one_smul]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_smul]
      · intro h
        exact (h (Finset.mem_univ 0)).elim
    apply coordinate_hyperplane_saturation_comparison n I ?_ P hP
    intro a ha
    apply hregular a
    rw [hl]
    exact ha
  ·
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra! hz
      apply hv
      exact funext hz
    let I₀ := orderedNormalizedIdeal I v k hk
    have hregular₀ := orderedNormalizedIdeal_regular I v k hk hregular
    have hP₀ : ∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction (n + 1) I₀.ideal d : ℚ) = P.eval (d : ℚ) := by
      obtain ⟨b, hb⟩ := hP
      refine ⟨b, fun d hd => ?_⟩
      rw [orderedNormalizedIdeal_hilbertFunction]
      exact hb d hd
    let J := saturatedCoordinateHyperplaneIdeal n I₀.ideal I₀.homogeneous
    have hJ := saturatedCoordinateHyperplaneIdeal_eventual_polynomial n I₀.ideal
      I₀.homogeneous hregular₀ P hP₀
    refine ⟨J, hJ, ?_⟩
    intro t i
    exact ⟨(orderedHyperplaneCohomologyEquiv I v k hk t i).trans
      (saturatedCoordinateIdealRestrictionCohomologyEquiv n I₀.ideal I₀.homogeneous t i)⟩
#print axioms native_hyperplane_saturation_comparison_aux
end HodgeLean.Foundations.Library.Hilbert
