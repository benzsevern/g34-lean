module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

/-! # Vanishing of the logarithmic derivative error in a boundary chart -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E]

/-- C3: the derivative of an extended holomorphic chart is continuous at zero.
Source: finite-dimensional holomorphic calculus; Schmid, Invent. Math. 22
(1973), (4.12), for the extension to which this calculus applies. -/
theorem boundary_derivative_continuous {ψ : (Fin n → ℂ) → E}
    (hψ : AnalyticAt ℂ ψ 0) : ContinuousAt (fderiv ℂ ψ) 0 :=
  hψ.fderiv.continuousAt

/-- C3: every logarithmic derivative error tends to zero, along any approach
inside the chart, with all parameter directions retained.
Source: G34 v1.5, Proposition 8.5; continuity of holomorphic derivatives. -/
theorem boundary_logarithmic_error_tendsto {ψ : (Fin n → ℂ) → E}
    (hψ : AnalyticAt ℂ ψ 0) {X : Type*} {l : Filter X}
    {u : X → Fin n → ℂ} (hu : Tendsto u l (𝓝 0)) (j : Fin n) :
    Tendsto (fun x ↦ (2 * Real.pi * Complex.I * u x j) •
      fderiv ℂ ψ (u x) (Pi.single j 1)) l (𝓝 0) := by
  have hj : Tendsto (fun x ↦ u x j) l (𝓝 (0 : ℂ)) :=
    (continuous_apply j).continuousAt.tendsto.comp hu
  have he := ((boundary_derivative_continuous hψ).clm_apply
    (continuousAt_const (y := Pi.single j 1))).tendsto.comp hu
  simpa only [mul_zero, zero_smul, Function.comp_def] using
    ((tendsto_const_nhds.mul hj).smul he)

/-- C4, chart columns: a continuous infinitesimal-action column plus the
logarithmic error converges to its value on the boundary. This holds for
arbitrary finite parameter dimension, hence for all seventeen G34 columns.
Source: G34 v1.5, Proposition 8.5. -/
theorem boundary_derivative_columns_tendsto {ψ : (Fin n → ℂ) → E}
    (hψ : AnalyticAt ℂ ψ 0) (A : Fin n → (Fin n → ℂ) → E)
    (hA : ∀ j, ContinuousAt (A j) 0)
    {X : Type*} {l : Filter X} {u : X → Fin n → ℂ}
    (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun x j ↦ A j (u x) + (2 * Real.pi * Complex.I * u x j) •
      fderiv ℂ ψ (u x) (Pi.single j 1)) l (𝓝 (fun j ↦ A j 0)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [add_zero, Function.comp_def] using
    ((hA j).tendsto.comp hu).add (boundary_logarithmic_error_tendsto hψ hu j)

#print axioms boundary_derivative_continuous
#print axioms boundary_logarithmic_error_tendsto
#print axioms boundary_derivative_columns_tendsto
end HodgeLean.Foundations.Program
