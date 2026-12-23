module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualDeckEquivariance
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousLog

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistHolomorphy
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDeckEquivariance
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDiagonalLog

@[expose] public section

/-! # Deck invariance of the actual simultaneous untwist -/
noncomputable section
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- The continuous single-coordinate deck transformation on the product cover.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
def boundary_productDeckMap {n : ℕ} (j : Fin n) : C((Fin n → ℍ), (Fin n → ℍ)) where
  toFun := boundary_polydiscDeck j
  continuous_toFun := by
    unfold boundary_polydiscDeck
    exact continuous_pi fun k ↦ by
      by_cases hk : k = j
      · subst k
        simp only [Function.update_self]
        apply UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
        change Continuous (fun z : Fin n → ℍ ↦ (1 : ℂ) + (z j : ℂ))
        exact continuous_const.add (UpperHalfPlane.continuous_coe.comp (continuous_apply j))
      · simp only [Function.update_of_ne hk]
        exact continuous_apply k

/-- The actual filtration changes by inverse coordinate monodromy under a deck translation.
Source: Schmid, Invent. Math. 22 (1973), §4, inverse-transport convention.
-/
theorem boundary_actual_lifted_deck {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) (j : Fin n) (p : ℤ) :
    boundary_lifted V z₀ (boundary_polydiscDeck j z) p =
      (boundary_lifted V z₀ z p).map
        ((boundary_monodromy V z₀ j).symm.toLinearMap.baseChange ℂ) := by
  letI := boundary_productCover_simplyConnected (Fin n)
  exact boundary_liftedPeriod_deck V (boundary_cover n) (boundary_productDeckMap j)
    (boundary_cover_deck j) z₀ z p

/-- Exponential cancellation against inverse monodromy, on every subspace.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_exp_deck_cancel {H : Type*} [AddCommGroup H] [Module ℂ H]
    [Module.Finite ℂ H] (P : Submodule ℂ H) (T : H ≃ₗ[ℂ] H)
    (S N : Module.End ℂ H) (hS : IsNilpotent S) (hN : IsNilpotent N)
    (hc : Commute S N) (he : e1_expNil N = T.toLinearMap) :
    (P.map T.symm.toLinearMap).map (e1_expNil (S + N)) = P.map (e1_expNil S) := by
  rw [boundary_exp_add hc hS hN, he, ← Submodule.map_comp]
  congr 1
  ext x
  simp only [LinearMap.comp_apply, Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- Translating a coordinate adds its logarithm to the simultaneous exponent.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
theorem boundary_deck_exponent {H : Type*} [AddCommGroup H] [Module ℂ H]
    {n : ℕ} (N : Fin n → Module.End ℂ H) (z : Fin n → ℍ) (j : Fin n) :
    (∑ k, ((boundary_polydiscDeck j z) k : ℂ) • N k) =
      (∑ k, (z k : ℂ) • N k) + N j := by
  classical
  have he : ∀ k, ((boundary_polydiscDeck j z) k : ℂ) =
      (z k : ℂ) + if k = j then 1 else 0 := by
    intro k
    by_cases hk : k = j
    · subst k
      simp only [boundary_polydiscDeck, Function.update_self, ite_true]
      change (1 : ℂ) + (z j : ℂ) = (z j : ℂ) + 1
      exact add_comm _ _
    · simp only [boundary_polydiscDeck, Function.update_of_ne hk, hk, ite_false, add_zero]
  simp only [he, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The actual simultaneous untwist is invariant under every coordinate deck generator.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_actual_untwist_deck {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ)
    (hu : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1))
    (j : Fin n) (p : ℤ) :
    boundary_untwisted V z₀ (boundary_polydiscDeck j z) p =
      boundary_untwisted V z₀ z p := by
  let R := fun j ↦ e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap
  let N := fun j ↦ (R j).baseChange ℂ
  let f := Module.End.baseChangeHom ℚ ℂ (V.L.fiber (boundary_cover n z₀))
  have hlogs := boundary_actual_logs V z₀ hu
  have hn : IsNilpotent (N j) := (hlogs.1 j).map f
  have hs : IsNilpotent (∑ k, (z k : ℂ) • N k) :=
    boundary_complex_nilpotent_sum R hlogs.1 hlogs.2 (fun k ↦ (z k : ℂ))
  have hc : Commute (∑ k, (z k : ℂ) • N k) (N j) := by
    apply Commute.sum_left
    intro k _
    exact ((hlogs.2 k j).map f).smul_left (z k : ℂ)
  have hlog : R j = e1_logUnipotent (boundary_monodromy V z₀ j).toLinearMap := by
    have h := e1_monodromyLog_eq (K := ℚ) (T := (boundary_monodromy V z₀ j).toLinearMap)
      (m := 1) one_pos (by simpa only [pow_one] using hu j)
    calc
      _ = _ := h
      _ = _ := by ext x; simp
  have he : e1_expNil (N j) = (boundary_monodromy V z₀ j).toLinearMap.baseChange ℂ := by
    rw [← LimitMixedHodgeTop2.baseChange_expNil, hlog, e1_expNil_logUnipotent_aux (hu j)]
  unfold boundary_untwisted
  rw [boundary_actual_lifted_deck, boundary_deck_exponent]
  exact boundary_exp_deck_cancel (boundary_lifted V z₀ z p)
    (LinearEquiv.baseChange ℚ ℂ _ _ (boundary_monodromy V z₀ j))
    (∑ k, (z k : ℂ) • N k) (N j) hs hn hc he

/-- One coordinate deck translation multiplies the simultaneous exponential
by the corresponding actual monodromy.
Source: Schmid, Invent. Math. 22 (1973), §4, the exponential untwist. -/
theorem boundary_actual_expNil_deck {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (i : Fin n) (z : Fin n → ℍ) :
    e1_expNil (∑ k, (boundary_polydiscDeck i z k : ℂ) •
      (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ) =
    e1_expNil (∑ k, (z k : ℂ) •
      (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ) *
      (boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ := by
  classical
  let N := fun k ↦ (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ
  have hNi : IsNilpotent (N i) :=
    (e1_monodromyLog_isNilpotent (boundary_monodromy V z₀ i).toLinearMap).map
      (Module.End.baseChangeHom ℚ ℂ _)
  have hc : Commute (∑ k, (z k : ℂ) • N k) (N i) := by
    apply Commute.sum_left
    intro k _
    exact ((boundary_actual_log_commute V z₀ hT k i).map
      (Module.End.baseChangeHom ℚ ℂ _)).smul_left (z k : ℂ)
  have hs : (∑ k, (boundary_polydiscDeck i z k : ℂ) • N k) = (∑ k, (z k : ℂ) • N k) + N i := by
    have ht (k : Fin n) : (boundary_polydiscDeck i z k : ℂ) • N k =
        (z k : ℂ) • N k + if k = i then N i else 0 := by
      by_cases hk : k = i
      · subst k
        simp [boundary_polydiscDeck, UpperHalfPlane.coe_vadd, add_smul, add_comm]
      · simp [boundary_polydiscDeck, Function.update_of_ne hk, hk]
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    simp
  have he : e1_expNil (N i) = (boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ := by
    have hlog := e1_monodromyLog_eq (m := 1) (by norm_num) (by simpa using hT i)
    norm_num only [Nat.cast_one, inv_one, one_smul, pow_one] at hlog
    change e1_expNil ((e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ) = _
    rw [← LimitMixedHodgeTop2.baseChange_expNil, hlog, e1_expNil_logUnipotent (hT i)]
  change e1_expNil (∑ k, (boundary_polydiscDeck i z k : ℂ) • N k) = _
  rw [hs, LimitMixedHodgeTop2.expNil_add_of_commute hc
    (boundary_simultaneous_log_nilpotent V z₀ hT (fun k ↦ (z k : ℂ))) hNi, he]

#print axioms boundary_actual_expNil_deck

/-- The actual simultaneous untwist is invariant under every coordinate
deck generator, with no extra equivariance hypothesis.
Source: Schmid, Invent. Math. 22 (1973), §4, descent of ψ in (4.12). -/
theorem boundary_actual_untwisted_deck {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (i : Fin n) (z : Fin n → ℍ) (p : ℤ) :
    boundary_untwisted V z₀ (boundary_polydiscDeck i z) p = boundary_untwisted V z₀ z p := by
  rw [boundary_untwisted, boundary_actual_lifted_deck_coordinate,
    boundary_actual_expNil_deck V z₀ hT, boundary_untwisted, ← Submodule.map_comp]
  have hid : (boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ ∘ₗ
      (boundary_monodromy V z₀ i).symm.toLinearMap.baseChange ℂ = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    simp
  apply congrArg (fun f : Module.End ℂ (V.L.cFiber (boundary_cover n z₀)) ↦
    (boundary_lifted V z₀ z p).map f)
  apply LinearMap.ext
  intro x
  exact congrArg (e1_expNil (∑ k, (z k : ℂ) •
    (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ))
    (LinearMap.congr_fun hid x)

#print axioms boundary_actual_untwisted_deck
end HodgeLean.Foundations.Program
