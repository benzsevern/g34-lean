module

public import HodgeLean.Foundations.Library.Hilbert.HyperplaneNormalization

@[expose] public section

/-! # Putting the selected regular equation in the first coordinate -/
noncomputable section
open MvPolynomial
namespace HodgeLean.Foundations.Library.Hilbert

/-- Permute the chosen pivot to the first coordinate before applying the
already constructed linear-equation coordinate change. -/
def firstLinearEquationCoordinateEquiv {n : ℕ} (v : Fin (n + 1) → ℂ)
    (k : Fin (n + 1)) (hk : v k ≠ 0) :
    MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  (MvPolynomial.renameEquiv ℂ (Equiv.swap 0 k)).trans (linearEquationCoordinateEquiv v k hk)

theorem firstLinearEquationCoordinateEquiv_X {n : ℕ} (v : Fin (n + 1) → ℂ)
    (k : Fin (n + 1)) (hk : v k ≠ 0) :
    firstLinearEquationCoordinateEquiv v k hk (X 0) = ∑ j, v j • X j := by
  rw [firstLinearEquationCoordinateEquiv, AlgEquiv.trans_apply,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left,
    linearEquationCoordinateEquiv_X]

theorem firstLinearEquationCoordinateEquiv_homogeneous {n : ℕ} (v : Fin (n + 1) → ℂ)
    (k : Fin (n + 1)) (hk : v k ≠ 0) (d : ℕ)
    (a : MvPolynomial (Fin (n + 1)) ℂ) (ha : a.IsHomogeneous d) :
    (firstLinearEquationCoordinateEquiv v k hk a).IsHomogeneous d ∧
      ((firstLinearEquationCoordinateEquiv v k hk).symm a).IsHomogeneous d := by
  constructor
  · change (linearEquationCoordinateEquiv v k hk
      (MvPolynomial.rename (Equiv.swap 0 k) a)).IsHomogeneous d
    exact (linearEquationCoordinateEquiv_homogeneous v k hk d _ ha.rename_isHomogeneous).1
  · change (MvPolynomial.rename (Equiv.swap 0 k).symm
      ((linearEquationCoordinateEquiv v k hk).symm a)).IsHomogeneous d
    exact (linearEquationCoordinateEquiv_homogeneous v k hk d a ha).2.rename_isHomogeneous

/-- The actual saturated ideal after putting the equation in the first coordinate. -/
def normalizedFirstHyperplaneIdeal {n : ℕ} (I : SaturatedIdeal n)
    (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (hk : v k ≠ 0) : SaturatedIdeal n :=
  homogeneousSaturatedIdealMap (firstLinearEquationCoordinateEquiv v k hk).symm
    (fun d a ha => ⟨(firstLinearEquationCoordinateEquiv_homogeneous v k hk d a ha).2,
      by simpa only [AlgEquiv.symm_symm] using
        (firstLinearEquationCoordinateEquiv_homogeneous v k hk d a ha).1⟩) I

/-- Checked: a regular linear equation becomes the first regular coordinate
on the transported coordinate quotient.
Source: Nitsure §2, regular hyperplanes and homogeneous coordinate changes. -/
theorem normalizedFirstHyperplaneIdeal_regular {n : ℕ} (I : SaturatedIdeal n)
    (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (hk : v k ≠ 0)
    (hreg : ∀ a : MvPolynomial (Fin (n + 1)) ℂ,
      a * (∑ j, v j • X j) ∈ I.ideal → a ∈ I.ideal) :
    ∀ a : MvPolynomial (Fin (n + 1)) ℂ,
      a * X 0 ∈ (normalizedFirstHyperplaneIdeal I v k hk).ideal →
        a ∈ (normalizedFirstHyperplaneIdeal I v k hk).ideal := by
  intro a ha
  change a * X 0 ∈ I.ideal.map (firstLinearEquationCoordinateEquiv v k hk).symm.toRingHom at ha
  change a ∈ I.ideal.map (firstLinearEquationCoordinateEquiv v k hk).symm.toRingHom
  rw [homogeneous_map_mem_iff, AlgEquiv.symm_symm] at ha ⊢
  rw [map_mul, firstLinearEquationCoordinateEquiv_X] at ha
  exact hreg _ ha

/-- Normalization leaves every homogeneous quotient rank unchanged. -/
theorem normalizedFirstHyperplaneIdeal_hilbertFunction {n : ℕ} (I : SaturatedIdeal n)
    (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (hk : v k ≠ 0) (d : ℕ) :
    quotientHilbertFunction n (normalizedFirstHyperplaneIdeal I v k hk).ideal d =
      quotientHilbertFunction n I.ideal d :=
  homogeneous_map_hilbertFunction (firstLinearEquationCoordinateEquiv v k hk).symm
    (fun d a ha => ⟨(firstLinearEquationCoordinateEquiv_homogeneous v k hk d a ha).2,
      by simpa only [AlgEquiv.symm_symm] using
        (firstLinearEquationCoordinateEquiv_homogeneous v k hk d a ha).1⟩) I.ideal d

#print axioms firstLinearEquationCoordinateEquiv
#print axioms firstLinearEquationCoordinateEquiv_X
#print axioms firstLinearEquationCoordinateEquiv_homogeneous
#print axioms normalizedFirstHyperplaneIdeal
#print axioms normalizedFirstHyperplaneIdeal_regular
#print axioms normalizedFirstHyperplaneIdeal_hilbertFunction
end HodgeLean.Foundations.Library.Hilbert
