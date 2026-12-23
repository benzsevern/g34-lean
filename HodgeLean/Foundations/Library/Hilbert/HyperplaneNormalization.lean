module

public import HodgeLean.Foundations.Library.Hilbert.HomogeneousCoordinateTransport

@[expose] public section

/-! # Normalizing a regular hyperplane without changing Hilbert data -/
noncomputable section
open MvPolynomial
namespace HodgeLean.Foundations.Library.Hilbert

/-- The saturated ideal in coordinates where the selected equation is a variable. -/
def normalizedHyperplaneIdeal {n : ℕ} (I : SaturatedIdeal n)
    (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (hk : v k ≠ 0) : SaturatedIdeal n :=
  homogeneousSaturatedIdealMap (linearEquationCoordinateEquiv v k hk).symm
    (fun d a ha => ⟨(linearEquationCoordinateEquiv_homogeneous v k hk d a ha).2,
      by simpa only [AlgEquiv.symm_symm] using
        (linearEquationCoordinateEquiv_homogeneous v k hk d a ha).1⟩) I

/-- Checked: an equation regular on S/I becomes a regular coordinate equation
on the transported coordinate quotient.
Source: Nitsure §2, regular hyperplane sections and homogeneous coordinate changes. -/
theorem normalizedHyperplaneIdeal_regular {n : ℕ} (I : SaturatedIdeal n)
    (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (hk : v k ≠ 0)
    (hreg : ∀ a : MvPolynomial (Fin (n + 1)) ℂ,
      a * (∑ j, v j • X j) ∈ I.ideal → a ∈ I.ideal) :
    ∀ a : MvPolynomial (Fin (n + 1)) ℂ,
      a * X k ∈ (normalizedHyperplaneIdeal I v k hk).ideal →
        a ∈ (normalizedHyperplaneIdeal I v k hk).ideal := by
  intro a ha
  change a * X k ∈ I.ideal.map (linearEquationCoordinateEquiv v k hk).symm.toRingHom at ha
  change a ∈ I.ideal.map (linearEquationCoordinateEquiv v k hk).symm.toRingHom
  rw [homogeneous_map_mem_iff, AlgEquiv.symm_symm] at ha ⊢
  rw [map_mul, linearEquationCoordinateEquiv_X] at ha
  exact hreg _ ha

/-- Checked: normalization preserves the actual Hilbert function in all degrees.
Source: Hartshorne II.5, invariance of graded quotients under coordinate changes. -/
theorem normalizedHyperplaneIdeal_hilbertFunction {n : ℕ} (I : SaturatedIdeal n)
    (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (hk : v k ≠ 0) (d : ℕ) :
    quotientHilbertFunction n (normalizedHyperplaneIdeal I v k hk).ideal d =
      quotientHilbertFunction n I.ideal d := by
  exact homogeneous_map_hilbertFunction (linearEquationCoordinateEquiv v k hk).symm
    (fun d a ha => ⟨(linearEquationCoordinateEquiv_homogeneous v k hk d a ha).2,
      by simpa only [AlgEquiv.symm_symm] using
        (linearEquationCoordinateEquiv_homogeneous v k hk d a ha).1⟩) I.ideal d

/-- Checked: the original eventual Hilbert polynomial also applies to the
normalized ideal, with exactly the same threshold.
Source: Hartshorne II.5, invariance of homogeneous coordinate ranks. -/
theorem normalizedHyperplaneIdeal_eventual_polynomial {n : ℕ} (I : SaturatedIdeal n)
    (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (hk : v k ≠ 0)
    (P : Polynomial ℚ) (b : ℕ)
    (hP : ∀ d ≥ b, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) :
    ∀ d ≥ b, (quotientHilbertFunction n (normalizedHyperplaneIdeal I v k hk).ideal d : ℚ) =
      P.eval (d : ℚ) := by
  intro d hd
  rw [normalizedHyperplaneIdeal_hilbertFunction]
  exact hP d hd

#print axioms normalizedHyperplaneIdeal
#print axioms normalizedHyperplaneIdeal_regular
#print axioms normalizedHyperplaneIdeal_hilbertFunction
#print axioms normalizedHyperplaneIdeal_eventual_polynomial
end HodgeLean.Foundations.Library.Hilbert
