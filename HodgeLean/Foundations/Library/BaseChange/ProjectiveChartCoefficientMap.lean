module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveChartPolynomial

@[expose] public section

/-! # Actual coefficient extension in standard projective coordinates -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open MvPolynomial HomogeneousLocalization
namespace AlgebraicGeometry.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) (i : Fin (n + 1))
local notation "GR" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "GA" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A

/-- The original homogeneous-localization map with its target coordinate simplified. -/
def chartCoefficientMap : Away GR (X i) →+* Away GA (X i) :=
  HomogeneousLocalization.map (mvMapGraded R A n) (by
    rintro x ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    change X i ^ k = (MvPolynomial.map (algebraMap R A)) (X i ^ k)
    rw [map_pow, MvPolynomial.map_X])

@[simp] theorem chartCoefficientMap_ratio (j : Fin (n + 1)) :
    chartCoefficientMap R A n i (ratio R n i j) = ratio A n i j := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk ((MvPolynomial.map (algebraMap R A)) (X j)) _ =
    Localization.mk (X j) _
  simp only [MvPolynomial.map_X]
  congr 1
  apply Subtype.ext
  change (MvPolynomial.map (algebraMap R A)) (X i ^ 1) = X i ^ 1
  rw [map_pow, MvPolynomial.map_X]

@[simp] theorem chartCoefficientMap_algebraMap (r : R) :
    chartCoefficientMap R A n i (algebraMap R _ r) =
      algebraMap A _ (algebraMap R A r) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk ((MvPolynomial.map (algebraMap R A)) (C r)) _ =
    Localization.mk (C (algebraMap R A r)) _
  simp only [MvPolynomial.map_C]
  congr 1
  apply Subtype.ext
  exact map_one (mvMapGraded R A n)

/-- Coefficient extension on a projective chart is exactly polynomial coefficient
extension in the remaining variables.
Source: Hartshorne, Algebraic Geometry, II.3, affine base change. -/
theorem chartCoefficientMap_polynomial :
    (chartPolynomialEquiv A n i).toRingHom.comp (chartCoefficientMap R A n i) =
      (MvPolynomial.map (algebraMap R A)).comp (chartPolynomialEquiv R n i).toRingHom := by
  apply RingHom.ext
  intro z
  have hz : z ∈ Algebra.adjoin R (Set.range (ratio R n i)) := by
    rw [adjoin_range_ratio]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    change chartDehomogenize A n i (chartCoefficientMap R A n i (ratio R n i j)) =
      MvPolynomial.map (algebraMap R A) (chartDehomogenize R n i (ratio R n i j))
    rw [chartCoefficientMap_ratio, chartDehomogenize_ratio, chartDehomogenize_ratio]
    split <;> simp only [map_one, map_X]
  | algebraMap r =>
    change chartDehomogenize A n i (chartCoefficientMap R A n i (algebraMap R _ r)) =
      MvPolynomial.map (algebraMap R A) (chartDehomogenize R n i (algebraMap R _ r))
    rw [chartCoefficientMap_algebraMap, chartDehomogenize_algebraMap,
      chartDehomogenize_algebraMap, map_C]
  | add x y _ _ hx hy =>
    change _ = _ at hx hy ⊢
    simp only [RingHom.comp_apply, map_add] at hx hy ⊢
    rw [hx, hy]
  | mul x y _ _ hx hy =>
    simp only [RingHom.comp_apply, map_mul] at hx hy ⊢
    rw [hx, hy]

#print axioms chartCoefficientMap
#print axioms chartCoefficientMap_ratio
#print axioms chartCoefficientMap_algebraMap
#print axioms chartCoefficientMap_polynomial
end AlgebraicGeometry.ProjSpace
