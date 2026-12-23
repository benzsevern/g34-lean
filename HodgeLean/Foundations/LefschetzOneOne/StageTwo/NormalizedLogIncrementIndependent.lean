module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedExponentialCover
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! Independence of the actual normalized logarithmic endpoint increment. -/
noncomputable section
set_option maxHeartbeats 200000
open Topology
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Two continuous normalized logarithmic lifts of one path have the same endpoint increment.
Source: Hatcher, Algebraic Topology, Proposition 1.34; Voisin I, Theorem 11.30. -/
theorem normalizedLog_increment_independent
    (f g : C(unitInterval, ℂ)) (h : normalizedExpCover ∘ f = normalizedExpCover ∘ g) :
    f 1 - f 0 = g 1 - g 0 := by
  have he (t : unitInterval) : normalizedExpCover (f t - g t) = normalizedExpCover 0 := by
    apply Subtype.ext
    have ht := congrArg Subtype.val (congrFun h t)
    change Complex.exp ((2 * Real.pi * Complex.I) * f t) =
      Complex.exp ((2 * Real.pi * Complex.I) * g t) at ht
    change Complex.exp ((2 * Real.pi * Complex.I) * (f t - g t)) =
      Complex.exp ((2 * Real.pi * Complex.I) * 0)
    rw [mul_sub, Complex.exp_sub, ht, div_self (Complex.exp_ne_zero _), mul_zero,
      Complex.exp_zero]
  have hc := normalizedExpCover_isAddQuotient.isCoveringMap.const_of_comp
    (f.continuous.sub g.continuous) (fun t u => (he t).trans (he u).symm)
    (1 : unitInterval) (0 : unitInterval)
  change f 1 - g 1 = f 0 - g 0 at hc
  linear_combination hc

#print axioms normalizedLog_increment_independent
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
