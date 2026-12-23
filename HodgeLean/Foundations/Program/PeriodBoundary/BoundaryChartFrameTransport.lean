module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryNormalCrossingExtension
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPolydiscGeometry

@[expose] public section


/-!
# Extended graph frames in a retained reference fibre

A bounded matrix chart extends across all coordinate hyperplanes. A fixed
linear marking then gives coordinate-holomorphic independent vectors in
the actual reference fibre, rather than only in a matrix model.
-/

noncomputable section
open Topology
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

/-- A bounded graph chart in any fixed complex reference fibre supplies
jointly holomorphic independent frames across the coordinate boundary.
The chart coordinates, their bounds, and their relation to the given
subspaces are explicit inputs to this analytic adapter.
Source: Gunning--Rossi, Analytic Functions of Several Complex Variables,
III.C; Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5. -/
theorem boundary_normalCrossing_frame_transport {n : ℕ} (hn : 0 < n)
    {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    (r s : ℕ) (e : (Fin r ⊕ Fin s → ℂ) ≃ₗ[ℂ] H)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U)
    (f : (Fin n → ℂ) → Matrix (Fin s) (Fin r) ℂ)
    (hf : ∀ k i, AnalyticOnNhd ℂ (fun u ↦ f u k i)
      {u | u ∈ U ∧ ∀ j, u j ≠ 0})
    (C : Matrix (Fin s) (Fin r) ℝ)
    (hb : ∀ k i, ∀ u ∈ U, (∀ j, u j ≠ 0) → ‖f u k i‖ ≤ C k i) :
    ∃ σ : Fin r → (Fin n → ℂ) → H,
      (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord H (σ i u)) U) ∧
      (∀ u, LinearIndependent ℂ (fun i ↦ σ i u)) ∧
      (∀ u ∈ U, (∀ j, u j ≠ 0) →
        Submodule.span ℂ (Set.range fun i ↦ σ i u) =
          (Submodule.span ℂ (Set.range (boundary_graphFrame (f u)))).map e.toLinearMap) := by
  obtain ⟨G, hG, heq, _, _⟩ :=
    boundary_normalCrossing_matrix_extension hn r s U hU f hf C hb
  refine ⟨fun i u ↦ e (boundary_graphFrame (G u) i), ?_, ?_, ?_⟩
  · intro i
    have hg : AnalyticOnNhd ℂ (fun u ↦ boundary_graphFrame (G u) i) U := by
      apply AnalyticOnNhd.pi
      rintro (j | k)
      · exact analyticOnNhd_const
      · exact hG k i
    let B := ((d1_coord H).toLinearMap.comp e.toLinearMap).toContinuousLinearMap
    simpa only [B, Function.comp_def, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_comp, LinearEquiv.coe_coe] using
      (B.analyticOnNhd Set.univ).comp hg (fun _ _ ↦ Set.mem_univ _)
  · intro u
    exact (boundary_graphFrame_independent (G u)).map' e.toLinearMap
      (LinearMap.ker_eq_bot.mpr e.injective)
  · intro u hu hnz
    dsimp only
    rw [heq ⟨hu, hnz⟩, Submodule.map_span, ← Set.range_comp]
    rfl

#print axioms boundary_normalCrossing_frame_transport

end HodgeLean.Foundations.Program
