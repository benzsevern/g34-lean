module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPeriodMetricComparison
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualDeckEquivariance

@[expose] public section

/-! # Growth of actual coordinate monodromy in the reference Hodge norm -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Coordinate deck translation of the actual Hodge norm equals applying
the actual rational monodromy to the vector in the retained fibre.
Source: Schmid, Invent. Math. 22 (1973), §4, flat polarization and the
Hodge-norm comparison in the proof of (4.5). -/
theorem boundary_referenceHodgeNormSq_deck {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (i : Fin n) (z : Fin n → ℍ) (x : V.L.cFiber (boundary_cover n z₀)) :
    boundary_referenceHodgeNormSq V z₀ (boundary_polydiscDeck i z) x =
      boundary_referenceHodgeNormSq V z₀ z
        ((boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ x) := by
  let g := LinearEquiv.baseChange ℚ ℂ _ _ (boundary_monodromy V z₀ i).symm
  have hi : ∀ u v, V.Q (boundary_cover n z₀)
      ((boundary_monodromy V z₀ i).symm u) ((boundary_monodromy V z₀ i).symm v) =
      V.Q (boundary_cover n z₀) u v := by
    intro u v
    have h := V.flat _ _ (Path.Homotopic.Quotient.mk (boundary_loop z₀ i))
      ((boundary_monodromy V z₀ i).symm u) ((boundary_monodromy V z₀ i).symm v)
    change V.Q (boundary_cover n z₀)
      ((boundary_monodromy V z₀ i) ((boundary_monodromy V z₀ i).symm u))
      ((boundary_monodromy V z₀ i) ((boundary_monodromy V z₀ i).symm v)) = _ at h
    simpa only [LinearEquiv.apply_symm_apply] using h.symm
  have hg : e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g :=
    e1bor_IsRealIsometry.baseChange _ hi
  have h := d1b_hodgeNormSq_act V.weight (V.Q (boundary_cover n z₀))
    (d1_hodgeNumbers V (boundary_cover n z₀)) hg (boundary_lifted_mem_periodDomain V z₀ z)
    ((boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ x)
  have hflag : d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ (boundary_polydiscDeck i z) := by
    funext p
    exact (boundary_actual_lifted_deck_coordinate V z₀ i z p).symm
  have hgx : g ((boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ x) = x := by
    have hid : (boundary_monodromy V z₀ i).symm.toLinearMap.baseChange ℂ ∘ₗ
        (boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ = LinearMap.id := by
      rw [← LinearMap.baseChange_comp]
      simp
    exact LinearMap.congr_fun hid x
  rw [hgx, hflag] at h
  rw [boundary_reference_hodgeNormSq_eq_d1b V z₀ (boundary_polydiscDeck i z) x,
    boundary_reference_hodgeNormSq_eq_d1b V z₀ z
      ((boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ x)]
  exact h

#print axioms boundary_referenceHodgeNormSq_deck

/-- Natural powers of the actual coordinate monodromy are measured by
natural deck translations in the original moving Hodge norm.
Source: Schmid, Invent. Math. 22 (1973), proof of (4.5). -/
theorem boundary_referenceHodgeNormSq_monodromy_pow {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (i : Fin n) (z : Fin n → ℍ) (k : ℕ) (x : V.L.cFiber (boundary_cover n z₀)) :
    boundary_referenceHodgeNormSq V z₀ (Function.update z i ((k : ℝ) +ᵥ z i)) x =
      boundary_referenceHodgeNormSq V z₀ z
        (((boundary_monodromy V z₀ i).toLinearMap ^ k).baseChange ℂ x) := by
  classical
  induction k generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_vadd, Function.update_eq_self, pow_zero,
      LinearMap.baseChange_one, Module.End.one_apply]
  | succ k ih =>
    have hz : Function.update z i (((k + 1 : ℕ) : ℝ) +ᵥ z i) =
        boundary_polydiscDeck i (Function.update z i ((k : ℝ) +ᵥ z i)) := by
      simp only [boundary_polydiscDeck, Function.update_self, Function.update_idem,
        Nat.cast_add, Nat.cast_one, vadd_vadd, add_comm]
    rw [hz, boundary_referenceHodgeNormSq_deck, ih, pow_succ, LinearMap.baseChange_mul]
    rfl

#print axioms boundary_referenceHodgeNormSq_monodromy_pow

/-- Powers of every actual coordinate monodromy obey one polynomial
Hodge-norm growth bound with the corresponding coordinate height retained.
Source: Schmid, Invent. Math. 22 (1973), proof of (4.5), the norm estimate. -/
theorem boundary_monodromy_pow_hodge_bound {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (z : Fin n → ℍ) (i : Fin n) (k : ℕ)
      (x : V.L.cFiber (boundary_cover n z₀)),
      boundary_referenceHodgeNormSq V z₀ z
        (((boundary_monodromy V z₀ i).toLinearMap ^ k).baseChange ℂ x) ≤
      (1 + (k : ℝ) / (z i).im) ^ (2 * B) * boundary_referenceHodgeNormSq V z₀ z x := by
  classical
  obtain ⟨B, hB, hb⟩ := boundary_referenceHodgeNormSq_vadd_bound hn V z₀
  refine ⟨B, hB, ?_⟩
  intro z i k x
  let t : Fin n → ℝ := Function.update (fun _ ↦ 0) i k
  have he : (fun j ↦ t j +ᵥ z j) = Function.update z i ((k : ℝ) +ᵥ z i) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [t]
    · simp [t, Function.update_of_ne hj, hj]
  have hp : (∏ j, (1 + |t j| / (z j).im) ^ (2 * B)) =
      (1 + (k : ℝ) / (z i).im) ^ (2 * B) := by
    calc
      _ = (1 + |t i| / (z i).im) ^ (2 * B) :=
        Finset.prod_eq_single i (fun j _ hj ↦ by simp [t, Function.update_of_ne hj]) (by simp)
      _ = _ := by simp [t, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
  have h := hb z t x
  rw [he, boundary_referenceHodgeNormSq_monodromy_pow, hp] at h
  exact h

#print axioms boundary_monodromy_pow_hodge_bound
end HodgeLean.Foundations.Program
