module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryTranslatedDerivative
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! # From a local chart identity to the translated derivative equation -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- C5: differentiating an actual local identity between the bounded chart
and a normalized action chart gives the pointwise equation consumed by the
matrix adapter. The chart derivative `e` is retained, rather than an
arbitrarily chosen target matrix.
Source: G34 v1.5, Theorem 6.2 and Proposition 8.5; chain rule in complex charts. -/
theorem boundary_chart_chain_rule
    (period ψ : (Fin n → ℂ) → E) (u : Fin n → ℂ)
    (hp : DifferentiableAt ℂ period u) (hψ : DifferentiableAt ℂ ψ u)
    (a : ℂ) (j : Fin n) (chart : E → E) (e : E →L[ℂ] E)
    (hc : HasFDerivAt chart e (period u))
    (act : ℂ × E → E) (A : E)
    (ha : HasFDerivAt act
      ((ContinuousLinearMap.fst ℂ ℂ E).smulRight A + ContinuousLinearMap.snd ℂ ℂ E)
      (0, ψ u))
    (heq : (fun s ↦ chart (period (boundary_logMotion a u j s))) =ᶠ[𝓝 0]
      (fun s ↦ act (s, ψ (boundary_logMotion a u j s)))) :
    e (fderiv ℂ period u ((a * u j) • Pi.single j 1)) =
      A + (a * u j) • fderiv ℂ ψ u (Pi.single j 1) := by
  have hm : boundary_logMotion a u j 0 = u := by
    simp only [boundary_logMotion, mul_zero, Complex.exp_zero, sub_self, zero_smul, add_zero]
  have hs : Pi.single j (u j) = u j • Pi.single j (1 : ℂ) := by
    ext k
    by_cases h : j = k
    · subst k; simp
    · simp [Ne.symm h]
  have hv := boundary_logMotion_derivative a u j
  have hpd := (show HasFDerivAt period (fderiv ℂ period u)
      (boundary_logMotion a u j 0) by simpa only [hm] using hp.hasFDerivAt).comp_hasDerivAt 0 hv
  have hψd := (show HasFDerivAt ψ (fderiv ℂ ψ u)
      (boundary_logMotion a u j 0) by simpa only [hm] using hψ.hasFDerivAt).comp_hasDerivAt 0 hv
  have hleft := (show HasFDerivAt chart e
      ((period ∘ boundary_logMotion a u j) 0) by
    simpa only [Function.comp_def, hm] using hc).comp_hasDerivAt 0 hpd
  have hpair := (hasDerivAt_id (0 : ℂ)).prodMk hψd
  have hright := (show HasFDerivAt act _
      ((fun s ↦ (s, (ψ ∘ boundary_logMotion a u j) s)) 0) by
    simpa only [Function.comp_def, hm] using ha).comp_hasDerivAt 0 hpair
  have he := hleft.unique (hright.congr_of_eventuallyEq heq)
  simpa only [Function.comp_def, hs, map_smul, smul_smul,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul] using he

#print axioms boundary_chart_chain_rule
end HodgeLean.Foundations.Program
