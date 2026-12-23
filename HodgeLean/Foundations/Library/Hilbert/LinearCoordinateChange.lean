module

public import HodgeLean.Foundations.Library.Hilbert.IdealHyperplaneSequence
public import HodgeLean.Foundations.Library.Hilbert.HilbertData

@[expose] public section

/-! # A homogeneous coordinate change for a nonzero linear equation

Checked: the substitution and its inverse are literal polynomial maps.
This is the algebraic normalization needed before comparing the native covers.
-/
noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Library.Hilbert

/-- The part of the equation away from the chosen nonzero coefficient. -/
def linearCoordinateTail {n : ℕ} (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ j ∈ Finset.univ.erase k, v j • X j

/-- The substitution sending the chosen variable to the equation. -/
def linearCoordinateForward {n : ℕ} (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ :=
  fun j => if j = k then v k • X k + linearCoordinateTail v k else X j

/-- The inverse substitution, solving the equation for the chosen variable. -/
def linearCoordinateBackward {n : ℕ} (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ :=
  fun j => if j = k then (v k)⁻¹ • (X k - linearCoordinateTail v k) else X j

/-- A substitution fixing the other coordinates fixes the equation's tail. -/
theorem linearCoordinateTail_aeval {n : ℕ} (v : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    (w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
    (hw : ∀ j, j ≠ k → w j = X j) :
    aeval w (linearCoordinateTail v k) = linearCoordinateTail v k := by
  unfold linearCoordinateTail
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul, aeval_X, hw j (Finset.mem_erase.mp hj).1]

/-- Checked: solving for a coordinate with nonzero coefficient gives inverse
polynomial substitutions in both orders.
Source: Hartshorne II.2, linear coordinates on projective space. -/
def linearEquationCoordinateEquiv {n : ℕ} (v : Fin (n + 1) → ℂ)
    (k : Fin (n + 1)) (hk : v k ≠ 0) :
    MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ := by
  let f : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ := aeval (linearCoordinateForward v k)
  let g : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ := aeval (linearCoordinateBackward v k)
  have hfX : ∀ j, f (X j) = linearCoordinateForward v k j := fun j => aeval_X _ j
  have hgX : ∀ j, g (X j) = linearCoordinateBackward v k j := fun j => aeval_X _ j
  have hf : f (linearCoordinateTail v k) = linearCoordinateTail v k :=
    linearCoordinateTail_aeval v k _ (fun j hj => by
      simp only [linearCoordinateForward, if_neg hj])
  have hg : g (linearCoordinateTail v k) = linearCoordinateTail v k :=
    linearCoordinateTail_aeval v k _ (fun j hj => by
      simp only [linearCoordinateBackward, if_neg hj])
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · ext j : 1
    change f (g (X j)) = X j
    by_cases hj : j = k
    · subst j
      rw [hgX, linearCoordinateBackward, if_pos rfl]
      rw [map_smul, map_sub, hf]
      rw [hfX, linearCoordinateForward, if_pos rfl]
      rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hk, one_smul]
    · rw [hgX, linearCoordinateBackward, if_neg hj, hfX, linearCoordinateForward, if_neg hj]
  · ext j : 1
    change g (f (X j)) = X j
    by_cases hj : j = k
    · subst j
      rw [hfX, linearCoordinateForward, if_pos rfl]
      rw [map_add, map_smul, hg]
      rw [hgX, linearCoordinateBackward, if_pos rfl]
      rw [smul_smul, mul_inv_cancel₀ hk, one_smul, sub_add_cancel]
    · rw [hfX, linearCoordinateForward, if_neg hj, hgX, linearCoordinateBackward, if_neg hj]

/-- The coordinate change sends the chosen variable to the original equation. -/
theorem linearEquationCoordinateEquiv_X {n : ℕ} (v : Fin (n + 1) → ℂ)
    (k : Fin (n + 1)) (hk : v k ≠ 0) :
    linearEquationCoordinateEquiv v k hk (X k) = ∑ j, v j • X j := by
  change aeval (linearCoordinateForward v k) (X k) = _
  rw [aeval_X]
  rw [linearCoordinateForward, if_pos rfl]
  unfold linearCoordinateTail
  exact (Finset.add_sum_erase Finset.univ (fun j => v j • (X j : MvPolynomial (Fin (n + 1)) ℂ)) (Finset.mem_univ k))

/-- Both substitutions preserve homogeneous degree. -/
theorem linearEquationCoordinateEquiv_homogeneous {n : ℕ} (v : Fin (n + 1) → ℂ)
    (k : Fin (n + 1)) (hk : v k ≠ 0) (d : ℕ)
    (a : MvPolynomial (Fin (n + 1)) ℂ) (ha : a.IsHomogeneous d) :
    (linearEquationCoordinateEquiv v k hk a).IsHomogeneous d ∧
      ((linearEquationCoordinateEquiv v k hk).symm a).IsHomogeneous d := by
  have ht : (linearCoordinateTail v k).IsHomogeneous 1 := by
    unfold linearCoordinateTail
    change (∑ j ∈ Finset.univ.erase k, v j • X j) ∈ homogeneousSubmodule (Fin (n + 1)) ℂ 1
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (isHomogeneous_X ℂ j)
  have hF : ∀ j, (linearCoordinateForward v k j).IsHomogeneous 1 := by
    intro j
    unfold linearCoordinateForward
    split_ifs
    · exact (homogeneousSubmodule (Fin (n + 1)) ℂ 1).add_mem
        ((homogeneousSubmodule (Fin (n + 1)) ℂ 1).smul_mem _ (isHomogeneous_X ℂ k)) ht
    · exact isHomogeneous_X ℂ j
  have hG : ∀ j, (linearCoordinateBackward v k j).IsHomogeneous 1 := by
    intro j
    unfold linearCoordinateBackward
    split_ifs
    · exact (homogeneousSubmodule (Fin (n + 1)) ℂ 1).smul_mem _
        ((homogeneousSubmodule (Fin (n + 1)) ℂ 1).sub_mem (isHomogeneous_X ℂ k) ht)
    · exact isHomogeneous_X ℂ j
  constructor
  · change (aeval (linearCoordinateForward v k) a).IsHomogeneous d
    simpa only [Nat.one_mul] using ha.aeval (linearCoordinateForward v k) hF
  · change (aeval (linearCoordinateBackward v k) a).IsHomogeneous d
    simpa only [Nat.one_mul] using ha.aeval (linearCoordinateBackward v k) hG

#print axioms linearEquationCoordinateEquiv
#print axioms linearEquationCoordinateEquiv_X
#print axioms linearEquationCoordinateEquiv_homogeneous
end HodgeLean.Foundations.Library.Hilbert
