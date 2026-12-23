module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousProjectionEnvelope
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFiniteCoordinateComparison

@[expose] public section


/-! # Vertical height truncation on the actual product covering -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Truncate all covering heights at a positive level, retaining each real
coordinate and the original product covering coordinates.
Source: Beardon, The Geometry of Discrete Groups, §7.2, vertical
upper-half-plane coordinates; Schmid, Invent. Math. 22 (1973), §8. -/
def boundary_heightClamp {n : ℕ} (z : Fin n → ℍ) (t : ℝ) (ht : 0 < t) : Fin n → ℍ :=
  fun i ↦ ⟨⟨(z i).re, min (z i).im t⟩, lt_min (z i).im_pos ht⟩

/-- Height truncation retains the literal real coordinate.
Source: the definition of vertical height truncation. -/
theorem boundary_heightClamp_re {n : ℕ} (z : Fin n → ℍ) (t : ℝ) (ht : 0 < t) (i : Fin n) :
    (boundary_heightClamp z t ht i).re = (z i).re := rfl

/-- The truncated imaginary coordinate is the minimum of the old and new heights.
Source: the definition of vertical height truncation. -/
theorem boundary_heightClamp_im {n : ℕ} (z : Fin n → ℍ) (t : ℝ) (ht : 0 < t) (i : Fin n) :
    (boundary_heightClamp z t ht i).im = min (z i).im t := rfl

#print axioms boundary_heightClamp
#print axioms boundary_heightClamp_re
#print axioms boundary_heightClamp_im


/-- Every covering point is unchanged once the natural truncation height
exceeds all its finitely many coordinate heights.
Source: finite products and `exists_nat_gt`; Schmid, Invent. Math. 22
(1973), §8, height truncation. -/
theorem boundary_heightClamp_eventually_eq {n : ℕ} (z : Fin n → ℍ) :
    ∀ᶠ k : ℕ in Filter.atTop, boundary_heightClamp z ((k : ℝ) + 1) (by positivity) = z := by
  have hEach (i : Fin n) : ∀ᶠ k : ℕ in Filter.atTop, (z i).im ≤ (k : ℝ) + 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (z i).im
    refine Filter.eventually_atTop.mpr ⟨N, ?_⟩
    intro k hk
    have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  filter_upwards [Filter.eventually_all.mpr hEach] with k hk
  funext i
  apply UpperHalfPlane.ext
  apply Complex.ext
  · rfl
  · exact min_eq_left (hk i)

#print axioms boundary_heightClamp_eventually_eq

end HodgeLean.Foundations.Program
