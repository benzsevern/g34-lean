module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPolydiscGeometry

@[expose] public section

/-!
# Actual monodromy logarithms and the flat polarization

The logarithms are those of the deposited coordinate transports, not a
chosen family of operators. Their skewness holds on the whole rational
reference fibre, in every weight.
-/

noncomputable section
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program

/-- The actual coordinate monodromy logarithms lie in the Lie algebra of
the reference polarization isometries.
Source: Schmid, Invent. Math. 22 (1973), §4, logarithms in the rational
polarization Lie algebra; Cattani--Kaplan--Schmid, Ann. of Math. 123 (1986),
§1. -/
theorem boundary_coordinate_log_skew {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : Fin n → ℍ) (j : Fin n) :
    ∀ x y,
      V.Q (boundary_cover n z₀)
        (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap x) y +
      V.Q (boundary_cover n z₀) x
        (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap y) = 0 := by
  exact e1_monodromyLog_skew (V.Q (boundary_cover n z₀))
    (fun x y ↦ V.flat _ _ _ x y)

#print axioms boundary_coordinate_log_skew

/-- The actual simultaneous complex logarithm is skew for the
complexified reference polarization, with the full rational marking
retained. This linear Lie-algebra assertion does not assert nilpotence
of the sum or an exponential isometry.
Source: Schmid, Invent. Math. 22 (1973), §4, complexification of the
polarization Lie algebra. -/
theorem boundary_simultaneous_log_skew {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : Fin n → ℍ) (c : Fin n → ℂ)
    (x y : V.L.cFiber (boundary_cover n z₀)) :
    (V.Q (boundary_cover n z₀)).baseChange ℂ
      ((∑ j, c j • (e1_monodromyLog
        (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ) x) y +
    (V.Q (boundary_cover n z₀)).baseChange ℂ x
      ((∑ j, c j • (e1_monodromyLog
        (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ) y) = 0 := by
  have hs : ∀ j,
      (V.Q (boundary_cover n z₀)).baseChange ℂ
        ((e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ x) y +
      (V.Q (boundary_cover n z₀)).baseChange ℂ x
        ((e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ y) = 0 := by
    intro j
    exact e1bor_skew_baseChange (boundary_coordinate_log_skew V z₀ j) x y
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← mul_add, hs j, mul_zero]

#print axioms boundary_simultaneous_log_skew

end HodgeLean.Foundations.Program
