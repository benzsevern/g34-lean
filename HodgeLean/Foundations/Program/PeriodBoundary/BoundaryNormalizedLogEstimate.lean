module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateLogEstimate

@[expose] public section

/-! # Logarithm bounds after normalization to the reference flag -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- The inverse-height bound for the actual coordinate logarithms survives
real polarization normalization to the retained reference flag, with the
same constant for all normalization choices.
Source: Schmid, Invent. Math. 22 (1973), §8, normalization preceding (8.14);
invariance of the Hodge norm under real polarization isometries. -/
theorem boundary_normalized_coordinate_log_hodge_bound {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Fin n → ℍ)
      (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)),
      e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g →
      d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ →
      ∀ (i : Fin n), 1 ≤ (z i).im → ∀ x : V.L.cFiber (boundary_cover n z₀),
      boundary_referenceHodgeNormSq V z₀ z₀
        (g ((e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ (g.symm x))) ≤
        (C / (z i).im ^ 2) * boundary_referenceHodgeNormSq V z₀ z₀ x := by
  obtain ⟨C, hC, hb⟩ := boundary_coordinate_log_hodge_bound_aux hn V z₀ hT
  refine ⟨C, hC, ?_⟩
  intro z g hg hgz i hy x
  have hnorm : ∀ v : V.L.cFiber (boundary_cover n z₀),
      boundary_referenceHodgeNormSq V z₀ z₀ (g v) = boundary_referenceHodgeNormSq V z₀ z v := by
    intro v
    calc
      _ = d1b_hodgeNormSq V.weight (V.Q (boundary_cover n z₀))
          (boundary_lifted V z₀ z₀) (g v) := boundary_reference_hodgeNormSq_eq_d1b V z₀ z₀ _
      _ = d1b_hodgeNormSq V.weight (V.Q (boundary_cover n z₀))
          (d1b_act g (boundary_lifted V z₀ z)) (g v) :=
        congrArg (fun G ↦ d1b_hodgeNormSq V.weight (V.Q (boundary_cover n z₀)) G (g v)) hgz.symm
      _ = d1b_hodgeNormSq V.weight (V.Q (boundary_cover n z₀))
          (boundary_lifted V z₀ z) v := d1b_hodgeNormSq_act V.weight
        (V.Q (boundary_cover n z₀)) (d1_hodgeNumbers V (boundary_cover n z₀))
        hg (boundary_lifted_mem_periodDomain V z₀ z) v
      _ = _ := (boundary_reference_hodgeNormSq_eq_d1b V z₀ z v).symm
  have h := hb z i hy (g.symm x)
  rw [← hnorm, ← hnorm, g.apply_symm_apply] at h
  exact h

#print axioms boundary_normalized_coordinate_log_hodge_bound
end HodgeLean.Foundations.Program
