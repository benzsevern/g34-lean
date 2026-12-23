module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateChartVariation

@[expose] public section


/-! # Exact comparison of coordinate and simultaneous untwists -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Changing a single covering coordinate factors the actual simultaneous
exponential into its central value and the relative coordinate exponential.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27),
commutativity of the simultaneous monodromy logarithms. -/
theorem boundary_actual_expNil_update {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (i : Fin n) (v : ℍ) :
    e1_expNil (∑ k, (Function.update z i v k : ℂ) •
      (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ) =
    e1_expNil (∑ k, (z k : ℂ) •
      (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ) *
    e1_expNil (((v : ℂ) - (z i : ℂ)) •
      (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ) := by
  classical
  let N := fun k ↦ (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ
  let c : ℂ := (v : ℂ) - (z i : ℂ)
  have hc : Commute (∑ k, (z k : ℂ) • N k) (c • N i) := by
    apply Commute.sum_left
    intro k _
    exact (((boundary_actual_log_commute V z₀ hT k i).map
      (Module.End.baseChangeHom ℚ ℂ _)).smul_left (z k : ℂ)).smul_right c
  have hs : (∑ k, (Function.update z i v k : ℂ) • N k) =
      (∑ k, (z k : ℂ) • N k) + c • N i := by
    have ht (k : Fin n) : (Function.update z i v k : ℂ) • N k =
        (z k : ℂ) • N k + if k = i then c • N i else 0 := by
      by_cases hk : k = i
      · subst k
        simp only [Function.update_self, ite_true]
        rw [← add_smul]
        congr 1
        dsimp [c]
        ring
      · simp only [Function.update_of_ne hk, hk, ite_false, add_zero]
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change e1_expNil (∑ k, (Function.update z i v k : ℂ) • N k) = _
  rw [hs]
  exact LimitMixedHodgeTop2.expNil_add_of_commute hc
    (boundary_simultaneous_log_nilpotent V z₀ hT (fun k ↦ (z k : ℂ)))
    (((e1_monodromyLog_isNilpotent (boundary_monodromy V z₀ i).toLinearMap).map
      (Module.End.baseChangeHom ℚ ℂ _)).smul c)

#print axioms boundary_actual_expNil_update

/-- Along a covering coordinate, the simultaneous untwist is the relative
coordinate untwist followed by one fixed central exponential. The exponent
uses the original common reference fibre and sign convention.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_coordinateUntwist_simultaneous {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (i : Fin n) (v : ℍ) (p : ℤ) :
    boundary_untwisted V z₀ (Function.update z i v) p =
      (boundary_coordinateUntwist V z₀ z i ((v : ℂ) - (z i : ℂ)) p).map
        (e1_expNil (∑ k, (z k : ℂ) •
          (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ)) := by
  have hv : UpperHalfPlane.ofComplex ((z i : ℂ) + ((v : ℂ) - (z i : ℂ))) = v := by
    apply UpperHalfPlane.ext
    have hc : (z i : ℂ) + ((v : ℂ) - (z i : ℂ)) = (v : ℂ) := by ring
    rw [hc, UpperHalfPlane.ofComplex_apply_of_im_pos v.im_pos]
  rw [boundary_coordinateUntwist, hv, boundary_untwisted,
    boundary_actual_expNil_update V z₀ z hT i v, ← Submodule.map_comp]
  rfl

#print axioms boundary_coordinateUntwist_simultaneous

/-- A recovered normalized coordinate chart gives the simultaneous untwist
by a fixed central linear map on the entire coordinate slice.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_coordinateChart_simultaneous {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (i : Fin n) (v : ℍ)
    (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀))
    (hrec : d1b_cell (boundary_lifted V z₀ z₀)
      (boundary_coordinateChart V z₀ z i g ((v : ℂ) - (z i : ℂ)) : _) =
      d1b_act g (boundary_coordinateUntwist V z₀ z i ((v : ℂ) - (z i : ℂ))))
    (p : ℤ) :
    boundary_untwisted V z₀ (Function.update z i v) p =
      (d1b_cell (boundary_lifted V z₀ z₀)
        (boundary_coordinateChart V z₀ z i g ((v : ℂ) - (z i : ℂ)) : _) p).map
        ((e1_expNil (∑ k, (z k : ℂ) •
          (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ)) ∘ₗ
          g.symm.toLinearMap) := by
  rw [boundary_coordinateUntwist_simultaneous V z₀ z hT i v p, hrec]
  change (boundary_coordinateUntwist V z₀ z i ((v : ℂ) - (z i : ℂ)) p).map _ =
    ((boundary_coordinateUntwist V z₀ z i ((v : ℂ) - (z i : ℂ)) p).map g.toLinearMap).map _
  rw [← Submodule.map_comp, LinearMap.comp_assoc, g.symm_comp,
    LinearMap.comp_id]

#print axioms boundary_coordinateChart_simultaneous
end HodgeLean.Foundations.Program
