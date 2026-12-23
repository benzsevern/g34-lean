module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryBoundedChartExtension

@[expose] public section


/-!
# Bounded chart extension across the coordinate boundary

The divisor equation is the product of the coordinates. Its germ is
nonzero at every point, including every intersection of boundary strata.
-/

noncomputable section
open Filter Topology

namespace HodgeLean.Foundations.Program

/-- The coordinate divisor has an analytic equation with a nonzero germ
at every point of complex affine space.
Source: Gunning--Rossi, Analytic Functions of Several Complex Variables,
III.C, normal-crossing divisors and the identity principle. -/
theorem boundary_coordinate_product_analytic (n : ℕ) :
    AnalyticOnNhd ℂ (fun u : Fin n → ℂ ↦ ∏ j, u j) Set.univ ∧
      ∀ x : Fin n → ℂ,
        ¬ ((fun u : Fin n → ℂ ↦ ∏ j, u j) =ᶠ[𝓝 x] fun _ ↦ 0) := by
  have h : AnalyticOnNhd ℂ (fun u : Fin n → ℂ ↦ ∏ j, u j) Set.univ := by
    apply Finset.analyticOnNhd_fun_prod
    intro j _
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticOnNhd _
  refine ⟨h, ?_⟩
  intro x hx
  have heq := h.eq_of_eventuallyEq analyticOnNhd_const hx
  have h1 := congrFun heq (fun _ ↦ 1)
  simpa only [Finset.prod_const_one, one_ne_zero] using h1

#print axioms boundary_coordinate_product_analytic

/-- Bounded holomorphic matrix coordinates on the complement of all
coordinate hyperplanes extend jointly across their intersections.
Source: Gunning--Rossi, Analytic Functions of Several Complex Variables,
III.C, Riemann extension theorem across an analytic subset. -/
theorem boundary_normalCrossing_matrix_extension {n : ℕ} (hn : 0 < n)
    (r s : ℕ) (U : Set (Fin n → ℂ)) (hU : IsOpen U)
    (f : (Fin n → ℂ) → Matrix (Fin s) (Fin r) ℂ)
    (hf : ∀ k i, AnalyticOnNhd ℂ (fun u ↦ f u k i)
      {u | u ∈ U ∧ ∀ j, u j ≠ 0})
    (C : Matrix (Fin s) (Fin r) ℝ)
    (hb : ∀ k i, ∀ u ∈ U, (∀ j, u j ≠ 0) → ‖f u k i‖ ≤ C k i) :
    ∃ G : (Fin n → ℂ) → Matrix (Fin s) (Fin r) ℂ,
      (∀ k i, AnalyticOnNhd ℂ (fun u ↦ G u k i) U) ∧
      Set.EqOn G f {u | u ∈ U ∧ ∀ j, u j ≠ 0} ∧
      (∀ k i, ∀ u ∈ U, ‖G u k i‖ ≤ C k i) ∧
      ∀ G' : (Fin n → ℂ) → Matrix (Fin s) (Fin r) ℂ,
        (∀ k i, ContinuousOn (fun u ↦ G' u k i) U) →
        Set.EqOn G' f {u | u ∈ U ∧ ∀ j, u j ≠ 0} → Set.EqOn G' G U := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have heq : U \ {u | (∏ j, u j) = 0} = {u | u ∈ U ∧ ∀ j, u j ≠ 0} := by
    ext u
    simp only [Set.mem_diff, Set.mem_setOf_eq, ne_eq, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_const]
  obtain ⟨hδ, hnz⟩ := boundary_coordinate_product_analytic (d + 1)
  have h := boundary_bounded_chart_extension d r s U hU (fun u ↦ ∏ j, u j)
    (hδ.mono (Set.subset_univ U)) (fun x _ ↦ hnz x) f
    (by simpa only [heq] using hf) C
    (by
      rw [heq]
      intro k i u hu
      exact hb k i u hu.1 hu.2)
  simpa only [heq] using h

#print axioms boundary_normalCrossing_matrix_extension

end HodgeLean.Foundations.Program
