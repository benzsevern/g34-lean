module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceComparisonMap

@[expose] public section

/-! # Polynomial coordinates on every standard projective chart -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open MvPolynomial HomogeneousLocalization
namespace AlgebraicGeometry.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1))
local notation "G" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "P" => MvPolynomial {j : Fin (n + 1) // j ≠ i} R

/-- The polynomial substitution setting the distinguished variable to one. -/
def chartSubstitution : MvPolynomial (Fin (n + 1)) R →+* P := by
  classical
  exact eval₂Hom C (fun j => if h : j = i then 1 else X ⟨j, h⟩)

@[simp] theorem chartSubstitution_pivot : chartSubstitution R n i (X i) = 1 := by
  classical
  unfold chartSubstitution
  rw [eval₂Hom_X', dite_eq_left rfl]

/-- Evaluation on the chart sets its distinguished homogeneous coordinate to one. -/
def chartDehomogenize : Away G (X i) →+* P :=
  (Localization.awayLift (chartSubstitution R n i) (X i)
    (by rw [chartSubstitution_pivot]; exact isUnit_one)).comp
    (algebraMap (Away G (X i)) (Localization.Away (X i : MvPolynomial (Fin (n + 1)) R)))

@[simp] theorem chartDehomogenize_ratio (j : Fin (n + 1)) :
    chartDehomogenize R n i (ratio R n i j) =
      if h : j = i then 1 else X ⟨j, h⟩ := by
  classical
  change Localization.awayLift (chartSubstitution R n i) (X i) (by rw [chartSubstitution_pivot]; exact isUnit_one)
    (Localization.mk (X j) ⟨X i ^ 1, ⟨1, rfl⟩⟩) = _
  rw [Localization.awayLift_mk (chartSubstitution R n i) (X i) (X j) 1
    (by rw [chartSubstitution_pivot, one_mul]) 1]
  rw [one_pow, mul_one]
  exact eval₂Hom_X' _ _ _

@[simp] theorem chartDehomogenize_algebraMap (r : R) :
    chartDehomogenize R n i (algebraMap R _ r) = C r := by
  change Localization.awayLift (chartSubstitution R n i) (X i) (by rw [chartSubstitution_pivot]; exact isUnit_one)
    ((algebraMap R (Away G (X i)) r).val) = _
  rw [val_algebraMap]
  rw [IsLocalization.Away.lift_eq]
  exact eval₂Hom_C _ _ _

/-- A standard projective chart is the polynomial algebra on the other coordinates.
Source: Hartshorne, Algebraic Geometry, II.2, construction of projective space. -/
def chartPolynomialEquiv : Away G (X i) ≃ₐ[R] P := by
  classical
  let g : Away G (X i) →ₐ[R] P :=
    { __ := chartDehomogenize R n i
      commutes' := chartDehomogenize_algebraMap R n i }
  let h : P →ₐ[R] Away G (X i) := aeval (fun j => ratio R n i j.1)
  have hg : ∀ j, g (ratio R n i j) = if h : j = i then 1 else X ⟨j, h⟩ :=
    chartDehomogenize_ratio R n i
  have hhg : ∀ z, h (g z) = z := by
    intro z
    have hz : z ∈ Algebra.adjoin R (Set.range (ratio R n i)) := by
      rw [adjoin_range_ratio]; trivial
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [hg]
      by_cases hj : j = i
      · subst j; rw [dite_eq_left rfl, map_one, ratio_self]
      · rw [dite_eq_right hj]; exact MvPolynomial.aeval_X _ _
    | algebraMap r => rw [g.commutes, h.commutes]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  have hgh : g.comp h = AlgHom.id R P := by
    apply MvPolynomial.algHom_ext
    intro j
    change g (h (X j)) = X j
    rw [MvPolynomial.aeval_X, hg, dite_eq_right j.2]
  exact
    { __ := g
      invFun := h
      left_inv := hhg
      right_inv := fun z => DFunLike.congr_fun hgh z }

#print axioms chartDehomogenize
#print axioms chartDehomogenize_ratio
#print axioms chartDehomogenize_algebraMap
#print axioms chartPolynomialEquiv
end AlgebraicGeometry.ProjSpace
