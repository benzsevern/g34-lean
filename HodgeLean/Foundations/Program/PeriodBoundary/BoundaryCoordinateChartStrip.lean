module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateChartDisk

@[expose] public section


/-! # Uniform bounded strip charts of the actual periodic untwist -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Periodicity extends the actual coordinate untwist's bounded disk chart
to a horizontal strip of half the radius, retaining the cell recovery
equation throughout the strip.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16)--(8.17). -/
theorem boundary_coordinateChart_bounded_strip {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1))
    (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ z : Fin n → ℍ,
      ∃ g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀),
        e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g ∧
        d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ ∧
        ∀ (i : Fin n), 1 ≤ (z i).im → 2 ≤ c * (z i).im →
          ∀ u : ℂ, |u.im| < c * (z i).im / 2 →
          ‖boundary_coordinateChart V z₀ z i g u‖ < r ∧
          d1b_cell (boundary_lifted V z₀ z₀) (boundary_coordinateChart V z₀ z i g u : _) =
            d1b_act g (boundary_coordinateUntwist V z₀ z i u) := by
  obtain ⟨c, hc, hhalf, hb⟩ := boundary_coordinateChart_bounded_disk hn V z₀ hT r hr
  refine ⟨c, hc, hhalf, ?_⟩
  intro z
  obtain ⟨g, hgQ, hgz, hg⟩ := hb z
  refine ⟨g, hgQ, hgz, ?_⟩
  intro i hy hR u hu
  let k := Int.floor u.re
  have hk₁ : (k : ℝ) ≤ u.re := Int.floor_le u.re
  have hk₂ : u.re < (k : ℝ) + 1 := Int.lt_floor_add_one u.re
  have hre : |(u - (k : ℂ)).re| < 1 := by
    rw [Complex.sub_re, Complex.intCast_re, abs_of_nonneg (by linarith)]
    linarith
  have him : |(u - (k : ℂ)).im| < c * (z i).im / 2 := by
    simpa only [Complex.sub_im, Complex.intCast_im, sub_zero] using hu
  have hnorm : ‖u - (k : ℂ)‖ < c * (z i).im := by
    have hn := Complex.norm_le_abs_re_add_abs_im (u - (k : ℂ))
    linarith
  have hcoord : boundary_coordinateChart V z₀ z i g (u - (k : ℂ)) =
      boundary_coordinateChart V z₀ z i g u := by
    simpa only [mul_one] using
      (boundary_coordinateChart_periodic V z₀ z hT i g).sub_int_mul_eq k (x := u)
  have hflag : boundary_coordinateUntwist V z₀ z i (u - (k : ℂ)) =
      boundary_coordinateUntwist V z₀ z i u := by
    simpa only [mul_one] using
      (boundary_coordinateUntwist_periodic V z₀ z hT i).sub_int_mul_eq k (x := u)
  have h := hg i hy (u - (k : ℂ)) hnorm
  rw [hcoord, hflag] at h
  exact h

#print axioms boundary_coordinateChart_bounded_strip
end HodgeLean.Foundations.Program
