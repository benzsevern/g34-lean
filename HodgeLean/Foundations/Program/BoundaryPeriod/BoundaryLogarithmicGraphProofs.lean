module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryTranslatedDerivative
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

noncomputable section
open Filter Topology
open scoped BigOperators
namespace HodgeLean.Foundations.Program

theorem boundary_logarithmic_graph_rebase_aux
    {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (N : Fin n → Module.End ℂ E) (hN : ∀ j k, N j * N k = 0)
    (P : (Fin n → ℂ) → Submodule ℂ E)
    (u : Fin n → ℂ) (j : Fin n) (hu : 0 < (u j).re) :
    let a : ℂ := 2 * Real.pi * Complex.I
    let U := fun t : Fin n → ℂ ↦
      LinearMap.id - ∑ k, (Complex.log (t k) / a) • N k
    (fun s ↦ (P (boundary_logMotion a u j s)).map (U u)) =ᶠ[𝓝 0]
      (fun s ↦ ((P (boundary_logMotion a u j s)).map
        (U (boundary_logMotion a u j s))).map (LinearMap.id + s • N j)) := by
  classical
  let a : ℂ := 2 * Real.pi * Complex.I
  let U := fun t : Fin n → ℂ ↦
    LinearMap.id - ∑ k, (Complex.log (t k) / a) • N k
  change (fun s ↦ (P (boundary_logMotion a u j s)).map (U u)) =ᶠ[𝓝 0] _
  have ha : a ≠ 0 := Complex.two_pi_I_ne_zero
  have hu₀ : u j ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hu
    exact (lt_irrefl 0) hu
  have hlo := Complex.neg_pi_lt_log_im (u j)
  have hhi : (Complex.log (u j)).im < Real.pi := by
    rw [Complex.log_im]
    exact Complex.arg_lt_pi_iff.mpr (Or.inl hu.le)
  let f : ℂ → ℝ := fun s ↦ (Complex.log (u j) + a * s).im
  have hf : Continuous f := Complex.continuous_im.comp
    (continuous_const.add (continuous_const.mul continuous_id))
  have hf₀ : f 0 ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [Set.mem_Ioo]
    simpa only [f, mul_zero, add_zero] using And.intro hlo hhi
  have hstrip : ∀ᶠ s in 𝓝 (0 : ℂ), f s ∈ Set.Ioo (-Real.pi) Real.pi :=
    (isOpen_Ioo.preimage hf).mem_nhds hf₀
  filter_upwards [hstrip] with s hs
  let v := boundary_logMotion a u j s
  have hvj : v j = u j * Complex.exp (a * s) := by
    simp only [v, boundary_logMotion, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    ring
  have hvk (k : Fin n) (hk : k ≠ j) : v k = u k := by
    simp only [v, boundary_logMotion, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne hk, smul_zero, add_zero]
  have hlog : Complex.log (v j) = Complex.log (u j) + a * s := by
    have hexp : Complex.exp (Complex.log (u j) + a * s) = v j := by
      rw [Complex.exp_add, Complex.exp_log hu₀, hvj]
    rw [← hexp]
    exact Complex.log_exp hs.1 hs.2.le
  have hsum :
      ∑ k, (Complex.log (v k) / a) • N k =
        (∑ k, (Complex.log (u k) / a) • N k) + s • N j := by
    calc
      _ = ∑ k, ((Complex.log (u k) / a) • N k + if k = j then s • N j else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = j
        · subst k
          rw [if_pos rfl, hlog, add_div, mul_comm a s, mul_div_cancel_right₀ _ ha, add_smul]
        · rw [if_neg hk, hvk k hk, add_zero]
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hUv : U v = U u - s • N j := by
    change LinearMap.id - _ = (LinearMap.id - _) - _
    rw [hsum, sub_add_eq_sub_sub]
  have hzero : (s • N j) * U v = s • N j := by
    change (s • N j) * (1 - ∑ k, (Complex.log (v k) / a) • N k) = s • N j
    rw [mul_sub, mul_one, Finset.mul_sum]
    simp only [mul_smul_comm, smul_mul_assoc, hN, smul_zero,
      Finset.sum_const_zero, sub_zero]
  change (P v).map (U u) = ((P v).map (U v)).map (LinearMap.id + s • N j)
  rw [← Submodule.map_comp]
  have hcomp : (LinearMap.id + s • N j).comp (U v) = U u := by
    change (1 + s • N j) * U v = U u
    rw [add_mul, one_mul, hzero, hUv, sub_add_cancel]
  rw [hcomp]


#print axioms boundary_logarithmic_graph_rebase_aux

end HodgeLean.Foundations.Program
