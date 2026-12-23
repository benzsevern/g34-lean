module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPeriodDistanceTopology
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedPeriodControl

@[expose] public section

/-! # Uniform normalized charts for the actual lifted period map -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Real polarization isometries normalize the actual lifted period map to
its retained reference flag. One positive distance radius then bounds the
same nilpotent chart coordinates at every covering point.
Source: Schmid, Invent. Math. 22 (1973), §8, the normalization preceding
(8.14); Griffiths--Schmid, Acta Math. 123 (1969), §9. -/
theorem boundary_actual_normalized_period_chart {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : Fin n → ℍ,
      ∃ g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀),
        e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g ∧
        d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ ∧
        ∀ w : Fin n → ℍ,
          d1b_dist V.weight (V.Q (boundary_cover n z₀))
            (d1_hodgeNumbers V (boundary_cover n z₀))
            (boundary_lifted V z₀ z) (boundary_lifted V z₀ w) < ENNReal.ofReal ε →
          ∃ Y : d1b_nilCoord (V.Q (boundary_cover n z₀)) (d1b_conj (boundary_lifted V z₀ z₀)),
            ‖Y‖ < r ∧ d1b_cell (boundary_lifted V z₀ z₀) (Y : _) =
              d1b_act g (boundary_lifted V z₀ w) := by
  have h₀ := boundary_lifted_mem_periodDomain V z₀ z₀
  obtain ⟨ε, hε, hcell⟩ := boundary_period_distance_bounded_cell V.weight
    (V.Q (boundary_cover n z₀)) (d1_hodgeNumbers V (boundary_cover n z₀)) h₀ r hr
  refine ⟨ε, hε, ?_⟩
  intro z
  obtain ⟨g, hg, hgz⟩ := d1b_act_transitive V.weight (V.Q (boundary_cover n z₀))
    (d1_hodgeNumbers V (boundary_cover n z₀)) (boundary_lifted_mem_periodDomain V z₀ z) h₀
  refine ⟨g, hg, hgz, ?_⟩
  intro w hw
  apply hcell (d1b_act g (boundary_lifted V z₀ w))
    (d1b_act_mem V.weight (V.Q (boundary_cover n z₀))
      (d1_hodgeNumbers V (boundary_cover n z₀)) hg (boundary_lifted_mem_periodDomain V z₀ w))
  have hd := d1b_dist_act V.weight (V.Q (boundary_cover n z₀))
    (d1_hodgeNumbers V (boundary_cover n z₀)) hg
    (boundary_lifted V z₀ z) (boundary_lifted V z₀ w)
  have hd₀ : d1b_dist V.weight (V.Q (boundary_cover n z₀))
      (d1_hodgeNumbers V (boundary_cover n z₀)) (boundary_lifted V z₀ z₀)
      (d1b_act g (boundary_lifted V z₀ w)) =
      d1b_dist V.weight (V.Q (boundary_cover n z₀))
      (d1_hodgeNumbers V (boundary_cover n z₀)) (boundary_lifted V z₀ z)
      (boundary_lifted V z₀ w) := by
    simpa only [hgz] using hd
  exact hd₀.trans_lt hw

#print axioms boundary_actual_normalized_period_chart
end HodgeLean.Foundations.Program
