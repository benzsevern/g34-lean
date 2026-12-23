module

public import HodgeLean.Foundations.Program.PeriodBoundary.ContinuousFlagGraphChart
public import HodgeLean.Foundations.Program.PeriodBoundary.SchmidContinuousExtension
public import HodgeLean.Foundations.Program.PeriodBoundary.FiniteMatrixLocalBound

@[expose] public section


/-!
# Geometric chart control for the simultaneous untwist

Checked: assembly from continuous boundary values, local graph coordinates
and finite-entry local bounds. Open: continuous boundary values and the
general local graph-coordinate statement.
-/

noncomputable section
open Topology Manifold
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

/-- The geometric bounded-chart input to Schmid's extension argument,
expressed in the retained reference fibre. All matrix entries are jointly
holomorphic off the coordinate divisor. One fixed marking and one bound
work on the entire punctured neighbourhood, including near intersections.
Source: Schmid, Invent. Math. 22 (1973), (4.12), p. 233 and
(8.34)--(8.35), p. 291. The full punctured-neighbourhood formulation follows
by shrinking a chart of the joint compact-dual extension. Schmid's proof
first obtains bounded chart control on a Hartogs region. -/
theorem schmid_bounded_chart_aux {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : Fin n → ℍ)
    (Λ : Submodule ℤ (V.L.fiber (boundary_cover n z₀)))
    (hΛ : ∀ j, e1_IsIntegralLattice (boundary_monodromy V z₀ j).toLinearMap Λ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1))
    (p : ℤ) (a : Fin n → ℂ) (ha : ∀ j, ‖a j‖ < 1) :
    ∃ U : TopologicalSpace.Opens (Fin n → ℂ), a ∈ U ∧
      (∀ u ∈ U, ∀ j, ‖u j‖ < 1) ∧
      ∃ (s : ℕ)
        (e : (Fin (Module.finrank ℂ (V.F p (boundary_cover n z₀))) ⊕ Fin s → ℂ)
          ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀))
        (f : (Fin n → ℂ) → Matrix (Fin s)
          (Fin (Module.finrank ℂ (V.F p (boundary_cover n z₀)))) ℂ)
        (C : Matrix (Fin s) (Fin (Module.finrank ℂ (V.F p (boundary_cover n z₀)))) ℝ),
        (∀ k i, AnalyticOnNhd ℂ (fun u ↦ f u k i)
          {u | u ∈ U ∧ ∀ j, u j ≠ 0}) ∧
        (∀ k i, ∀ u ∈ U, (∀ j, u j ≠ 0) → ‖f u k i‖ ≤ C k i) ∧
        (∀ z, (boundary_cover n z).val ∈ U →
          (Submodule.span ℂ (Set.range
            (boundary_graphFrame (f (boundary_cover n z).val)))).map e.toLinearMap =
              boundary_untwisted V z₀ z p) := by
  classical
  let Ω : TopologicalSpace.Opens (Fin n → ℂ) :=
    ⟨{u | ∀ j, ‖u j‖ < 1}, by
      simpa only [Set.setOf_forall] using
        isOpen_iInter_of_finite (fun j : Fin n ↦
          isOpen_lt (continuous_apply j).norm continuous_const)⟩
  have hI : boundary_punctured n ≤ Ω := fun u hu j ↦ (hu j).2
  obtain ⟨Ψ, hΨ, heq, hr⟩ := schmid_continuous_untwist_aux hn V z₀ Λ hΛ hT
  obtain ⟨U, haU, hU, s, e, f, hf, han, hgraph⟩ :=
    continuous_flag_graph_chart_aux Ω (boundary_punctured n) hI Ψ hΨ
      (boundary_descendedUntwist V z₀) heq
      (boundary_descendedUntwist_holomorphic V z₀ hT) p _
      (fun u hu ↦ hr u hu p) a ha
  obtain ⟨W, haW, hW, hb⟩ := finite_matrix_local_bound U a haU f hf
  refine ⟨W, haW, fun u hu ↦ hU (hW hu), s, e, f,
    fun k i ↦ ‖f a k i‖ + 1, ?_, ?_, ?_⟩
  · intro k i
    apply (han k i).mono
    intro u hu
    refine ⟨hW hu.1, ?_⟩
    intro j
    exact ⟨norm_pos_iff.mpr (hu.2 j), hU (hW hu.1) j⟩
  · intro k i u hu _
    exact hb k i u hu
  · intro z hz
    rw [hgraph _ (hW hz), congrFun (heq (boundary_cover n z)) p]
    exact boundary_descendedUntwist_cover V z₀ hT z p

#print axioms schmid_bounded_chart_aux

end HodgeLean.Foundations.Program
