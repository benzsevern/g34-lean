module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryDerivativeDecay
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Simultaneous interior approaches in a slit product chart -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program

/-- C4: every neighbourhood of the origin contains a sequence on the
positive diagonal. Every coordinate stays on the positive real slit and
is nonzero; the sequence approaches the origin simultaneously.
Source: G34 v1.5, Proposition 8.5, choice of an interior approach. -/
theorem boundary_positive_sequence {n : ℕ} (U : Set (Fin n → ℂ))
    (hU : U ∈ 𝓝 (0 : Fin n → ℂ)) :
    ∃ u : ℕ → Fin n → ℂ, (∀ k, u k ∈ U) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ k j, (u k j).im = 0 ∧ 0 < (u k j).re := by
  let v : ℕ → Fin n → ℂ := fun k _ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)
  have hv : Tendsto v atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hv.eventually hU)
  refine ⟨fun k ↦ v (k + N), fun k ↦ hN _ (Nat.le_add_left N k), ?_, ?_⟩
  · exact hv.comp (tendsto_add_atTop_nat N)
  · intro k j
    constructor
    · exact Complex.ofReal_im _
    · change 0 < 1 / (((k + N : ℕ) : ℝ) + 1)
      positivity

/-- The positive slit approach never meets a coordinate divisor.
Source: G34 v1.5, Proposition 8.5. -/
theorem boundary_positive_coordinate_ne_zero {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h
  simpa only [h, Complex.zero_re, lt_self_iff_false] using hz

#print axioms boundary_positive_sequence
#print axioms boundary_positive_coordinate_ne_zero
end HodgeLean.Foundations.Program
