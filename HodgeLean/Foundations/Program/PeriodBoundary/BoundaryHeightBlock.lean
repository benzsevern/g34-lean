module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryHeightClamp

@[expose] public section


/-! # Unit-height comparison of simultaneous truncations -/
noncomputable section
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- A coordinate variation estimate on short vertical intervals controls
one unit-height truncation block, uniformly in the original heights.
Source: Schmid, Invent. Math. 22 (1973), §8, exponential strip estimates;
the triangle inequality on a finite coordinate cube. -/
theorem boundary_heightClamp_block_bound {n : ℕ} {E : Type*} [PseudoMetricSpace E]
    (f : (Fin n → ℍ) → E) (z : Fin n → ℍ) (a m ε : ℝ)
    (ha : 0 < a) (ham : a ≤ m) (hz : ∀ j, a ≤ (z j).im)
    (hε : 0 ≤ ε)
    (hstep : ∀ x : Fin n → ℍ,
      (∀ j, (x j).re = (z j).re ∧ a ≤ (x j).im ∧ (x j).im ≤ m + 1) →
      ∀ i : Fin n, m ≤ (x i).im → ∀ v : ℍ,
      v.re = (x i).re → v.im = m →
      dist (f x) (f (Function.update x i v)) ≤ ε) :
    dist (f (boundary_heightClamp z (m + 1) (by linarith)))
      (f (boundary_heightClamp z m (by linarith))) ≤ n * ε := by
  classical
  let y := boundary_heightClamp z (m + 1) (by linarith)
  let t := boundary_heightClamp z m (by linarith)
  have h := boundary_finite_coordinate_comparison f y t ε ?_
  · simpa only [Fintype.card_fin] using h
  intro x hx i
  have hxdata : ∀ j, (x j).re = (z j).re ∧ a ≤ (x j).im ∧ (x j).im ≤ m + 1 := by
    intro j
    rcases hx j with hj | hj
    · rw [hj]
      exact ⟨rfl, le_min (hz j) (by linarith), min_le_right _ _⟩
    · rw [hj]
      exact ⟨rfl, le_min (hz j) ham, (min_le_right _ _).trans (by linarith)⟩
  by_cases hi : (z i).im ≤ m
  · have hxi : x i = t i := by
      rcases hx i with hh | hh
      · rw [hh]
        apply UpperHalfPlane.ext
        apply Complex.ext
        · rfl
        · change min (z i).im (m + 1) = min (z i).im m
          rw [min_eq_left (by linarith), min_eq_left hi]
      · exact hh
    rw [← hxi, Function.update_eq_self, dist_self]
    exact hε
  · have hmi : m ≤ (x i).im := by
      rcases hx i with hh | hh
      · rw [hh]
        exact le_min (le_of_not_ge hi) (by linarith)
      · rw [hh]
        exact le_min (le_of_not_ge hi) le_rfl
    exact hstep x hxdata i hmi (t i) (hxdata i).1.symm
      (min_eq_right (le_of_not_ge hi))

#print axioms boundary_heightClamp_block_bound
end HodgeLean.Foundations.Program
