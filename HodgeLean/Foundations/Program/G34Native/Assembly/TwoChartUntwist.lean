module

public import HodgeLean.Foundations.Program.MonodromyLinearDefs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Data.Countable.Basic

/-! # FM-0.3 instantiation steps I1 and I6 (generic forms)

Two of the steps that put Top's binders into the shape of the FM-0.3 core
(`G34TwoChart.two_chart_inconsistent`).

* I1, `expNil_comp_of_neg_intertwine`: if `N_j ∘ L = -(L ∘ M_j)` and all products `M_j M_k`
  vanish, then `expNil(Σ ℓ_j N_j) ∘ L = L ∘ (1 - Σ ℓ_j M_j)` (dimension at least `2`). At Top,
  `N_j = (e1_monodromyLog T_j) ⊗ ℂ`, `L = leftEmbed`, `M_j = SlitLog(j)`; the hypothesis
  `N_j ∘ L = -(L ∘ M_j)` is the second half of `g34_retained_signed_actual_log`. So the
  printed untwist `1 - Σ ℓ_j M_j` (`marked_limit_untwist`) is carried by `leftEmbed` to
  `expNil(+Σ ℓ_j log T_j)`, the same sign as `boundary_untwisted`.
* I6, `countable_linearEquiv`: the `ℚ`-linear equivalences between two finite-dimensional
  `ℚ`-spaces form a countable set. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.G34TwoChartUntwist

open HodgeLean.Foundations.Program

section Untwist

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 400000 in
/-- Powers of intertwined endomorphisms are intertwined.
Source: induction on the exponent. -/
theorem pow_comp_of_comp (L : W →ₗ[ℂ] V) (A : Module.End ℂ V) (B : Module.End ℂ W)
    (h : A ∘ₗ L = L ∘ₗ B) (k : ℕ) : (A ^ k) ∘ₗ L = L ∘ₗ (B ^ k) := by
  induction k with
  | zero => simp [LinearMap.comp_id, LinearMap.id_comp, Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      h, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]

set_option maxHeartbeats 400000 in
/-- Composition on the right distributes over finite sums.
Source: `LinearMap.sum_apply`. -/
theorem finsetSum_comp {κ : Type*} (s : Finset κ) (f : κ → Module.End ℂ V) (L : W →ₗ[ℂ] V) :
    (∑ k ∈ s, f k) ∘ₗ L = ∑ k ∈ s, f k ∘ₗ L := by
  ext x
  simp [LinearMap.sum_apply]

set_option maxHeartbeats 400000 in
/-- **I1 (generic).** If `N_j ∘ L = -(L ∘ M_j)` and `M_j M_k = 0` for all `j, k`, then the truncated
exponential of `Σ ℓ_j N_j` is carried by `L` to `1 - Σ ℓ_j M_j`, when `dim V ≥ 2`. Source:
`huntwist`, sign read against `printedUntwist`, `boundary_untwisted` and
`g34_retained_signed_actual_log`; `e1_expNil`. -/
theorem expNil_comp_of_neg_intertwine (L : W →ₗ[ℂ] V) (N : ι → Module.End ℂ V)
    (M : ι → Module.End ℂ W) (hM : ∀ j k, M j * M k = 0) (hN : ∀ j, N j ∘ₗ L = -(L ∘ₗ M j))
    (ℓ : ι → ℂ) (hdim : 2 ≤ Module.finrank ℂ V) :
    e1_expNil (∑ j, ℓ j • N j) ∘ₗ L = L ∘ₗ (1 - ∑ j, ℓ j • M j) := by
  set B : Module.End ℂ W := -∑ j, ℓ j • M j with hB
  have hAB : (∑ j, ℓ j • N j) ∘ₗ L = L ∘ₗ B := by
    refine LinearMap.ext fun x ↦ ?_
    have h' : ∀ j, N j (L x) = -(L (M j x)) := fun j ↦ by
      simpa using LinearMap.congr_fun (hN j) x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, h', hB,
      LinearMap.neg_apply, map_neg, map_sum, map_smul, smul_neg, Finset.sum_neg_distrib]
  have hBB : B * B = 0 := by
    rw [hB, neg_mul_neg, Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    rw [smul_mul_smul_comm, hM j k, smul_zero]
  have hBk : ∀ k, B ^ (k + 2) = 0 := by
    intro k
    rw [pow_add, sq, hBB, mul_zero]
  obtain ⟨e, he⟩ : ∃ e, Module.finrank ℂ V = e + 2 := ⟨Module.finrank ℂ V - 2, by omega⟩
  rw [e1_expNil, he, finsetSum_comp, Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∑ k ∈ Finset.range e, ((((k + 1 + 1).factorial : ℂ))⁻¹ •
      (∑ j, ℓ j • N j) ^ (k + 1 + 1)) ∘ₗ L = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [LinearMap.smul_comp, pow_comp_of_comp L _ B hAB, hBk k, LinearMap.comp_zero, smul_zero]
  rw [hz, zero_add, LinearMap.smul_comp, LinearMap.smul_comp, pow_comp_of_comp L _ B hAB,
    pow_comp_of_comp L _ B hAB, pow_one, pow_zero]
  simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, zero_add]
  rw [hB, sub_eq_add_neg, LinearMap.comp_add, add_comm]

end Untwist

set_option maxHeartbeats 400000 in
/-- **I6.** The `ℚ`-linear equivalences between two finite-dimensional `ℚ`-spaces form a
countable type (they embed in rational matrices of a fixed size).
`LinearMap.toMatrix`. -/
theorem countable_linearEquiv (V W : Type*) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] : Countable (V ≃ₗ[ℚ] W) := by
  let bV := Module.finBasis ℚ V
  let bW := Module.finBasis ℚ W
  have hinj : Function.Injective fun f : V ≃ₗ[ℚ] W ↦ LinearMap.toMatrix bV bW f.toLinearMap :=
    fun f g h ↦ LinearEquiv.toLinearMap_injective ((LinearMap.toMatrix bV bW).injective h)
  haveI : Countable (Matrix (Fin (Module.finrank ℚ W)) (Fin (Module.finrank ℚ V)) ℚ) :=
    inferInstanceAs (Countable (Fin (Module.finrank ℚ W) → Fin (Module.finrank ℚ V) → ℚ))
  exact hinj.countable

#print axioms expNil_comp_of_neg_intertwine
#print axioms countable_linearEquiv

end HodgeLean.Foundations.Program.G34Native.G34TwoChartUntwist
