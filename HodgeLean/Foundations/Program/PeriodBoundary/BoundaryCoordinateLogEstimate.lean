module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryMonodromyHodgeGrowth
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFiniteLogGrowth
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryReferenceHodgeCore
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLogBaseChange

@[expose] public section

/-! # Uniform height bounds for actual coordinate logarithms -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Actual coordinate logarithms have squared Hodge norm bounded uniformly
by inverse squared height, throughout the region of coordinate height at
least one. The same constant works for every coordinate and covering point.
Source: Schmid, Invent. Math. 22 (1973), proof of (4.5), finite logarithm
and polynomial monodromy estimates. -/
theorem boundary_coordinate_log_hodge_bound_aux {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Fin n → ℍ) (i : Fin n), 1 ≤ (z i).im →
      ∀ x : V.L.cFiber (boundary_cover n z₀),
      boundary_referenceHodgeNormSq V z₀ z
        ((e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ x) ≤
      (C / (z i).im ^ 2) * boundary_referenceHodgeNormSq V z₀ z x := by
  classical
  obtain ⟨B, hB, hb⟩ := boundary_monodromy_pow_hodge_bound hn V z₀
  let d := Module.finrank ℂ (V.L.cFiber (boundary_cover n z₀))
  let L : ℝ := ∑ j ∈ Finset.range d, ‖(-1 : ℂ) ^ j / (j + 1)‖ * (2 : ℝ) ^ (j + 1)
  let P : ℝ := (1 + (d : ℝ)) ^ (2 * B)
  let a : ℝ := 2 * L * Real.sqrt P
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (norm_nonneg _) (pow_nonneg (by norm_num) _)
  have hP : 0 ≤ P := by positivity
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg (by norm_num) hL) (Real.sqrt_nonneg P)
  refine ⟨a ^ 2 + 1, by nlinarith [sq_nonneg a], ?_⟩
  intro z i hy x
  letI c : InnerProductSpace.Core ℂ (V.L.cFiber (boundary_cover n z₀)) :=
    boundary_referenceHodgeCore V z₀ z
  letI := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := V.L.cFiber (boundary_cover n z₀))
  letI := InnerProductSpace.ofCore c.toCore
  have hnorm : ∀ v : V.L.cFiber (boundary_cover n z₀),
      boundary_referenceHodgeNormSq V z₀ z v = ‖v‖ ^ 2 :=
    boundary_referenceHodgeNormSq_eq_core_norm V z₀ z
  let T := (boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ
  let N := (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ
  let y := (z i).im
  let m := Nat.floor y
  have hypos : 0 < y := (z i).im_pos
  have hmy : (m : ℝ) ≤ y := Nat.floor_le hypos.le
  have hm1 : 1 ≤ m := by simpa [m, y] using (Nat.floor_mono hy)
  have hy2m : y ≤ 2 * (m : ℝ) := by
    have hlt : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
    have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hp : ∀ k : ℕ, k ≤ d → ‖((T ^ m) ^ k) x‖ ≤ Real.sqrt P * ‖x‖ := by
    intro k hk
    have hnum : ((m * k : ℕ) : ℝ) ≤ (d : ℝ) * y := by
      calc
        _ = (m : ℝ) * (k : ℝ) := by push_cast; rfl
        _ ≤ y * (k : ℝ) := mul_le_mul_of_nonneg_right hmy (Nat.cast_nonneg k)
        _ ≤ y * (d : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hypos.le
        _ = _ := mul_comm _ _
    have hcoef : (1 + ((m * k : ℕ) : ℝ) / y) ^ (2 * B) ≤ P := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      have hh : ((m * k : ℕ) : ℝ) / y ≤ (d : ℝ) := (div_le_iff₀ hypos).2 hnum
      linarith
    have hw := hb z i (m * k) x
    rw [LinearMap.baseChange_pow, pow_mul, hnorm, hnorm] at hw
    have hsq := hw.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖x‖))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg P) (norm_nonneg x))).mp
    simpa only [mul_pow, Real.sq_sqrt hP] using hsq
  have hTi : IsNilpotent (T - 1) := by
    have ht := (hT i).map (Module.End.baseChangeHom ℚ ℂ _)
    change IsNilpotent (((boundary_monodromy V z₀ i).toLinearMap - 1).baseChange ℂ) at ht
    simpa only [LinearMap.baseChange_sub, LinearMap.baseChange_one] using ht
  have hNr : e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap =
      e1_logUnipotent (boundary_monodromy V z₀ i).toLinearMap := by
    have he := e1_monodromyLog_eq (m := 1) (by norm_num) (by simpa using hT i)
    norm_num only [Nat.cast_one, inv_one, one_smul, pow_one] at he
    exact he
  have hN : e1_logUnipotent T = N := by
    change e1_logUnipotent ((boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ) = _
    rw [← boundary_logUnipotent_baseChange, ← hNr]
  have hlog : e1_logUnipotent (T ^ m) = m • N := by
    rw [e1_la2_logUnipotent_pow hTi, hN]
  have hbound := boundary_logUnipotent_action_bound (T ^ m) (Real.sqrt P) x hp
  change ‖e1_logUnipotent (T ^ m) x‖ ≤ L * Real.sqrt P * ‖x‖ at hbound
  rw [hlog, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ m (N x),
    norm_smul, Complex.norm_natCast] at hbound
  have hynorm : y * ‖N x‖ ≤ a * ‖x‖ := by
    calc
      _ ≤ (2 * (m : ℝ)) * ‖N x‖ := mul_le_mul_of_nonneg_right hy2m (norm_nonneg _)
      _ = 2 * ((m : ℝ) * ‖N x‖) := by ring
      _ ≤ 2 * (L * Real.sqrt P * ‖x‖) := mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = _ := by dsimp [a]; ring
  have hsq : (y * ‖N x‖) ^ 2 ≤ (a * ‖x‖) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hypos.le (norm_nonneg _)) (mul_nonneg ha (norm_nonneg _))).2 hynorm
  rw [hnorm, hnorm, div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hypos)).2
  nlinarith [sq_nonneg ‖x‖]

#print axioms boundary_coordinate_log_hodge_bound_aux
end HodgeLean.Foundations.Program
