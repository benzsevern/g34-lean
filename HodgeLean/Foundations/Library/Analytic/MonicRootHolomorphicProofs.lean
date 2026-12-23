module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
import HodgeLean.Foundations.AnalyticDivisorAlgebraic2
import HodgeLean.Foundations.Library.Analytic.MonicRootHolomorphicSteps

/-! # Holomorphy of continuous roots of monic polynomials: proof

The body assembles steps 2, 3 and 4 of `MonicRootHolomorphicSteps` (step 4a enters through
step 4); Osgood's lemma makes the coefficients analytic.
-/

public section

namespace HodgeLean.Foundations.Library.Analytic.MonicRootHolomorphic

/-- A continuous root of a monic polynomial whose coefficients are holomorphic on an open subset of
`ℂ^k` is holomorphic there. Source: Grauert–Remmert, *Coherent Analytic Sheaves* (1984), Ch. 2, §1
(Riemann extension off the discriminant locus; citation not checked against the text); Whitney,
*Complex Analytic Varieties* (1972), Ch. 1 (citation not checked against the text). -/
theorem differentiableOn_of_continuousOn_monic_root_aux {k d : ℕ} {U : Set (Fin k → ℂ)}
    (hU : IsOpen U) (a : Fin d → (Fin k → ℂ) → ℂ) (ha : ∀ i, DifferentiableOn ℂ (a i) U)
    (f : (Fin k → ℂ) → ℂ) (hf : ContinuousOn f U)
    (hroot : ∀ z ∈ U, f z ^ d + ∑ i : Fin d, a i z * f z ^ (i : ℕ) = 0) :
    DifferentiableOn ℂ f U := by
  have ha' : ∀ i, AnalyticOnNhd ℂ (a i) U := fun i ↦
    HodgeLean.Foundations.AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn_fin hU
      (ha i)
  intro p hp
  obtain ⟨e, b, δ, V, hVo, hVc, hpV, hVU, hb, hδ, hne, hrootV, hsimple⟩ :=
    MonicRootHolomorphicSteps.exists_local_simple_root_reduction hU a ha' f hroot hp
  have hd : ∀ x ∈ V, δ x ≠ 0 → DifferentiableAt ℂ f x := by
    intro x hx hδx
    refine MonicRootHolomorphicSteps.differentiableAt_of_continuousAt_simple_root b f
      (fun i ↦ (hb i x hx).differentiableAt)
      ((hf x (hVU hx)).continuousAt (hU.mem_nhds (hVU hx))) ?_ (hsimple x hx hδx)
    filter_upwards [hVo.mem_nhds hx] with z hz using hrootV z hz
  have hDV : DifferentiableOn ℂ f V :=
    MonicRootHolomorphicSteps.differentiableOn_of_continuousOn_of_differentiableAt_off_zeros
      hVo hVc δ hδ hpV hne f (hf.mono hVU) hd
  exact ((hDV p hpV).differentiableAt (hVo.mem_nhds hpV)).differentiableWithinAt

end HodgeLean.Foundations.Library.Analytic.MonicRootHolomorphic
