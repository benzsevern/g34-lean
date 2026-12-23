module

public import HodgeLean.Foundations.Library.Analytic.MonicRootHolomorphicProofs

/-! # Holomorphy of continuous roots of monic polynomials

Scope. A continuous function on an open subset of `ℂ^k` that is a root of a monic polynomial
with holomorphic coefficients is holomorphic. This is step L3.2a of the G34 Q0 unit 8 split: it
is the local form of the finite-lift statement
`G34Q0CoverageInputSteps.isHom_lift_of_finite`. Mathlib imports only.
-/

public section

namespace HodgeLean.Foundations.Library.Analytic.MonicRootHolomorphic

/-- A continuous root of a monic polynomial whose coefficients are holomorphic on an open subset of
`ℂ^k` is holomorphic there. Consumer: `G34Q0CoverageInputSteps.isHom_lift_of_finite_aux`
(`HodgeLean/Foundations/Program/G34Native/Assembly/G34Q0CoverageInputStepsProofs.lean`, L3.2b).
Source: Grauert–Remmert, *Coherent Analytic Sheaves* (1984), Ch. 2, §1 (Riemann extension off the
discriminant locus; citation not checked against the text); Whitney, *Complex Analytic Varieties*
(1972), Ch. 1 (citation not checked against the text). -/
theorem differentiableOn_of_continuousOn_monic_root {k d : ℕ} {U : Set (Fin k → ℂ)}
    (hU : IsOpen U) (a : Fin d → (Fin k → ℂ) → ℂ) (ha : ∀ i, DifferentiableOn ℂ (a i) U)
    (f : (Fin k → ℂ) → ℂ) (hf : ContinuousOn f U)
    (hroot : ∀ z ∈ U, f z ^ d + ∑ i : Fin d, a i z * f z ^ (i : ℕ) = 0) :
    DifferentiableOn ℂ f U :=
  differentiableOn_of_continuousOn_monic_root_aux hU a ha f hf hroot

#print axioms differentiableOn_of_continuousOn_monic_root

end HodgeLean.Foundations.Library.Analytic.MonicRootHolomorphic
