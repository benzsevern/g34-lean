module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistDeck

@[expose] public section

/-! # Deck cancellation for the actual single coordinate untwist -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program
open HodgeBlocks

set_option maxHeartbeats 400000 in
/-- Untwisting only the varying coordinate, relative to its fixed centre,
is invariant under its unit deck translation. All other covering coordinates
and the original reference marking are retained.
Source: Schmid, Invent. Math. 22 (1973), §8, the periodic map in (8.16). -/
theorem boundary_actual_coordinate_untwist_deck {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1))
    (i : Fin n) (v : ℍ) (p : ℤ) :
    (boundary_lifted V z₀ (Function.update z i ((1 : ℝ) +ᵥ v)) p).map
      (e1_expNil (((((1 : ℝ) +ᵥ v : ℍ) : ℂ) - (z i : ℂ)) •
        (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ)) =
    (boundary_lifted V z₀ (Function.update z i v) p).map
      (e1_expNil (((v : ℂ) - (z i : ℂ)) •
        (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ)) := by
  classical
  let N := (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ
  have hN : IsNilpotent N :=
    (e1_monodromyLog_isNilpotent (boundary_monodromy V z₀ i).toLinearMap).map
      (Module.End.baseChangeHom ℚ ℂ _)
  have he : e1_expNil N = (boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ := by
    have hlog := e1_monodromyLog_eq (m := 1) (by norm_num) (by simpa using hT i)
    norm_num only [Nat.cast_one, inv_one, one_smul, pow_one] at hlog
    change e1_expNil ((e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ) = _
    rw [← LimitMixedHodgeTop2.baseChange_expNil, hlog, e1_expNil_logUnipotent (hT i)]
  have hdeck : Function.update z i ((1 : ℝ) +ᵥ v) = boundary_polydiscDeck i (Function.update z i v) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [boundary_polydiscDeck]
    · simp [boundary_polydiscDeck, Function.update_of_ne hj]
  have hs : ((((1 : ℝ) +ᵥ v : ℍ) : ℂ) - (z i : ℂ)) • N =
      ((v : ℂ) - (z i : ℂ)) • N + N := by
    rw [UpperHalfPlane.coe_vadd]
    push_cast
    rw [show (1 : ℂ) + (v : ℂ) - (z i : ℂ) = ((v : ℂ) - (z i : ℂ)) + 1 by ring,
      add_smul, one_smul]
  rw [hdeck, boundary_actual_lifted_deck_coordinate, ← Submodule.map_comp]
  apply congrArg (fun f : Module.End ℂ (V.L.cFiber (boundary_cover n z₀)) ↦
    (boundary_lifted V z₀ (Function.update z i v) p).map f)
  apply LinearMap.ext
  intro x
  change e1_expNil (((((1 : ℝ) +ᵥ v : ℍ) : ℂ) - (z i : ℂ)) • N)
      (((boundary_monodromy V z₀ i).symm.toLinearMap.baseChange ℂ) x) =
    e1_expNil (((v : ℂ) - (z i : ℂ)) • N) x
  rw [hs, LimitMixedHodgeTop2.expNil_add_of_commute
    ((Commute.refl N).smul_left _) (hN.smul _) hN, he]
  change e1_expNil (((v : ℂ) - (z i : ℂ)) • N)
    (((boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ)
      (((boundary_monodromy V z₀ i).symm.toLinearMap.baseChange ℂ) x)) = _
  have hid : (boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ ∘ₗ
      (boundary_monodromy V z₀ i).symm.toLinearMap.baseChange ℂ = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    simp
  exact congrArg (e1_expNil (((v : ℂ) - (z i : ℂ)) • N)) (LinearMap.congr_fun hid x)

#print axioms boundary_actual_coordinate_untwist_deck
end HodgeLean.Foundations.Program
