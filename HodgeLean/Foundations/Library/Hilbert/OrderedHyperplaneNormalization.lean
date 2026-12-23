module

public import HodgeLean.Foundations.Library.Hilbert.FirstHyperplaneNormalization

@[expose] public section

/-! # Normalization with the complement in its original order -/
noncomputable section
open MvPolynomial
namespace HodgeLean.Foundations.Library.Hilbert

/-- Put the pivot first and retain the order of all other coordinates. -/
def orderedPivotEquiv {n : ℕ} (k : Fin (n + 1 + 1)) :
    Fin (n + 1 + 1) ≃ Fin (n + 1 + 1) :=
  Equiv.ofBijective (Fin.cases k k.succAbove) (by
    constructor
    · intro a b h
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ b => exact False.elim (Fin.succAbove_ne k b h.symm)
      | succ a =>
        cases b using Fin.cases with
        | zero => exact False.elim (Fin.succAbove_ne k a h)
        | succ b => exact congrArg Fin.succ (Fin.succAbove_right_injective h)
    · intro a
      refine Fin.succAboveCases k ?_ (fun j => ?_) a
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩)

/-- The equation substitution after the ordered pivot permutation. -/
def orderedEquationEquiv {n : ℕ} (v : Fin (n + 1 + 1) → ℂ)
    (k : Fin (n + 1 + 1)) (hk : v k ≠ 0) :
    MvPolynomial (Fin (n + 1 + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1 + 1)) ℂ :=
  (renameEquiv ℂ (orderedPivotEquiv k)).trans (linearEquationCoordinateEquiv v k hk)

theorem orderedEquationEquiv_zero {n : ℕ} (v : Fin (n + 1 + 1) → ℂ)
    (k : Fin (n + 1 + 1)) (hk : v k ≠ 0) :
    orderedEquationEquiv v k hk (X 0) = ∑ j, v j • X j := by
  rw [orderedEquationEquiv, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  exact linearEquationCoordinateEquiv_X v k hk

theorem orderedEquationEquiv_succ {n : ℕ} (v : Fin (n + 1 + 1) → ℂ)
    (k : Fin (n + 1 + 1)) (hk : v k ≠ 0) (j : Fin (n + 1)) :
    orderedEquationEquiv v k hk (X j.succ) = X (k.succAbove j) := by
  change aeval (linearCoordinateForward v k) (rename (orderedPivotEquiv k) (X j.succ)) = _
  rw [rename_X, aeval_X]
  exact if_neg (Fin.succAbove_ne k j)

theorem orderedEquationEquiv_homogeneous {n : ℕ} (v : Fin (n + 1 + 1) → ℂ)
    (k : Fin (n + 1 + 1)) (hk : v k ≠ 0) (d : ℕ)
    (a : MvPolynomial (Fin (n + 1 + 1)) ℂ) (ha : a.IsHomogeneous d) :
    (orderedEquationEquiv v k hk a).IsHomogeneous d ∧
      ((orderedEquationEquiv v k hk).symm a).IsHomogeneous d := by
  constructor
  · exact (linearEquationCoordinateEquiv_homogeneous v k hk d
      (rename (orderedPivotEquiv k) a) ha.rename_isHomogeneous).1
  · exact (linearEquationCoordinateEquiv_homogeneous v k hk d a ha).2.rename_isHomogeneous

/-- The actual ideal in the ordered normalized coordinates. -/
def orderedNormalizedIdeal {n : ℕ} (I : SaturatedIdeal (n + 1))
    (v : Fin (n + 1 + 1) → ℂ) (k : Fin (n + 1 + 1)) (hk : v k ≠ 0) :
    SaturatedIdeal (n + 1) :=
  homogeneousSaturatedIdealMap (orderedEquationEquiv v k hk).symm
    (fun d a ha => ⟨(orderedEquationEquiv_homogeneous v k hk d a ha).2,
      (orderedEquationEquiv_homogeneous v k hk d a ha).1⟩) I

/-- Checked: the ordered normalization makes the chosen regular equation X₀.
Source: Nitsure §2, regular hyperplane sections under a coordinate change. -/
theorem orderedNormalizedIdeal_regular {n : ℕ} (I : SaturatedIdeal (n + 1))
    (v : Fin (n + 1 + 1) → ℂ) (k : Fin (n + 1 + 1)) (hk : v k ≠ 0)
    (hreg : ∀ a : MvPolynomial (Fin (n + 1 + 1)) ℂ,
      a * (∑ j, v j • X j) ∈ I.ideal → a ∈ I.ideal) :
    ∀ a : MvPolynomial (Fin (n + 1 + 1)) ℂ,
      a * X 0 ∈ (orderedNormalizedIdeal I v k hk).ideal →
        a ∈ (orderedNormalizedIdeal I v k hk).ideal := by
  intro a ha
  change a * X 0 ∈ I.ideal.map (orderedEquationEquiv v k hk).symm.toRingHom at ha
  change a ∈ I.ideal.map (orderedEquationEquiv v k hk).symm.toRingHom
  rw [homogeneous_map_mem_iff, AlgEquiv.symm_symm] at ha ⊢
  rw [map_mul, orderedEquationEquiv_zero] at ha
  exact hreg _ ha

/-- Every homogeneous quotient rank is invariant under ordered normalization. -/
theorem orderedNormalizedIdeal_hilbertFunction {n : ℕ} (I : SaturatedIdeal (n + 1))
    (v : Fin (n + 1 + 1) → ℂ) (k : Fin (n + 1 + 1)) (hk : v k ≠ 0) (d : ℕ) :
    quotientHilbertFunction (n + 1) (orderedNormalizedIdeal I v k hk).ideal d =
      quotientHilbertFunction (n + 1) I.ideal d :=
  homogeneous_map_hilbertFunction (orderedEquationEquiv v k hk).symm
    (fun d a ha => ⟨(orderedEquationEquiv_homogeneous v k hk d a ha).2,
      (orderedEquationEquiv_homogeneous v k hk d a ha).1⟩) I.ideal d

#print axioms orderedPivotEquiv
#print axioms orderedEquationEquiv
#print axioms orderedEquationEquiv_zero
#print axioms orderedEquationEquiv_succ
#print axioms orderedEquationEquiv_homogeneous
#print axioms orderedNormalizedIdeal
#print axioms orderedNormalizedIdeal_regular
#print axioms orderedNormalizedIdeal_hilbertFunction
end HodgeLean.Foundations.Library.Hilbert
