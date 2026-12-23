module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateChartCentre
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPeriodicMatrixStrip

@[expose] public section


/-! # Exponentially small values of actual normalized untwist coordinates -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Actual normalized untwist coordinates are exponentially small times
the parameter norm on the middle of their growing strips. The original
reference chart and one normalization for every coordinate are retained.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16)--(8.17). -/
theorem boundary_coordinateChart_controlled_variation {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1))
    (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ z : Fin n → ℍ,
      ∃ g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀),
        e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g ∧
        d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ ∧
        ∀ (i : Fin n), 1 ≤ (z i).im → 8 ≤ c * (z i).im →
          ∀ u : ℂ, |u.im| < c * (z i).im / 4 →
          ‖boundary_coordinateChart V z₀ z i g u‖ < r ∧
          d1b_cell (boundary_lifted V z₀ z₀) (boundary_coordinateChart V z₀ z i g u : _) =
            d1b_act g (boundary_coordinateUntwist V z₀ z i u) ∧
          ‖boundary_coordinateChart V z₀ z i g u‖ ≤
            8 * r * Real.exp (-(Real.log 2 / 16) * (c * (z i).im)) * ‖u‖ := by
  obtain ⟨c, hc, hhalf, hb⟩ := boundary_coordinateChart_bounded_strip hn V z₀ hT r hr
  refine ⟨c, hc, hhalf, ?_⟩
  intro z
  obtain ⟨g, hgQ, hgz, hg⟩ := hb z
  refine ⟨g, hgQ, hgz, ?_⟩
  intro i hy hheight u hu
  have hrec := hg i hy (by linarith : 2 ≤ c * (z i).im)
  have hu' : |u.im| < c * (z i).im / 2 := by linarith
  refine ⟨(hrec u hu').1, (hrec u hu').2, ?_⟩
  have hdiff := boundary_coordinateChart_differentiable_strip V z₀ z i g
    (c * (z i).im / 2) (by
      have h := mul_le_mul_of_nonneg_right hhalf (z i).im_pos.le
      linarith [(z i).im_pos]) (fun u hu ↦ (hrec u hu).2)
  have hper : Function.Periodic
      (fun u : ℂ ↦ (boundary_coordinateChart V z₀ z i g u).1) 1 := by
    intro u
    exact congrArg Subtype.val (boundary_coordinateChart_periodic V z₀ z hT i g u)
  have hd := boundary_periodic_matrix_strip_variation _ (c * (z i).im / 2) r
    (by linarith) hr.le hdiff hper (fun v hv ↦ (hrec v hv).1.le) u (by
      convert hu using 1 <;> ring)
  rw [boundary_coordinateChart_zero V z₀ z i g hgz, Submodule.coe_zero, sub_zero] at hd
  change ‖(boundary_coordinateChart V z₀ z i g u).1‖ ≤ _
  convert hd using 1
  congr 3
  ring


#print axioms boundary_coordinateChart_controlled_variation

/-- Actual normalized untwist coordinates are exponentially small times
the parameter norm on the middle of their growing strips. The original
reference chart and one normalization for every coordinate are retained.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16)--(8.17). -/
theorem boundary_coordinateChart_variation {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1))
    (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ z : Fin n → ℍ,
      ∃ g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀),
        e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g ∧
        d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ ∧
        ∀ (i : Fin n), 1 ≤ (z i).im → 8 ≤ c * (z i).im →
          ∀ u : ℂ, |u.im| < c * (z i).im / 4 →
          ‖boundary_coordinateChart V z₀ z i g u‖ ≤
            8 * r * Real.exp (-(Real.log 2 / 16) * (c * (z i).im)) * ‖u‖ := by
  obtain ⟨c, hc, hhalf, hb⟩ := boundary_coordinateChart_controlled_variation hn V z₀ hT r hr
  refine ⟨c, hc, hhalf, ?_⟩
  intro z
  obtain ⟨g, hgQ, hgz, hg⟩ := hb z
  refine ⟨g, hgQ, hgz, ?_⟩
  intro i hy hheight u hu
  exact (hg i hy hheight u hu).2.2

#print axioms boundary_coordinateChart_variation
end HodgeLean.Foundations.Program
