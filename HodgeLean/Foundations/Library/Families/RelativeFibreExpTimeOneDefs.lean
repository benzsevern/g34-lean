module

public import HodgeLean.Foundations.Library.Families.RelativeExponentialGerm
public import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialDefs
public import HodgeLean.Foundations.Library.Families.SmoothPullbackEtaleSheets

/-! # Data for the time-one coordinate of a relative fibre exponential -/

@[expose] public noncomputable section

open Metric Set

namespace HodgeLean.Foundations.Library.Families.RelativeFibreExpTimeOne

/-- The derivative of a local multiplication in its second fibre variable at zero.
Source: Relative exponential charts along the zero section, §2, unit 3. -/
def verticalField {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (law : P × (E × E) → E) (a : P) (x : E) : E →L[ℂ] E :=
  fderiv ℂ (fun y ↦ law (a, (x, y))) 0

/-- An analytic solution through zero on a common time disc, with its analytic evaluation
at time one. The radius `S` controls the image in the fibre variable.
Source: Relative exponential charts along the zero section, §2, unit 3. -/
structure IsTimeOneFlow {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (law : P × (E × E) → E) (a₀ : P) (S δ T : ℝ) (F : (P × E) × ℂ → E) : Prop where
  analytic : AnalyticOnNhd ℂ F ((ball a₀ δ ×ˢ ball 0 δ) ×ˢ ball 0 T)
  analytic_timeOne : AnalyticOnNhd ℂ (fun p : P × E ↦ F (p, 1)) (ball a₀ δ ×ˢ ball 0 δ)
  initial : ∀ p ∈ ball a₀ δ ×ˢ ball 0 δ, F (p, 0) = 0
  stays : ∀ p ∈ ball a₀ δ ×ˢ ball 0 δ, MapsTo (fun t ↦ F (p, t)) (ball 0 T) (ball 0 S)
  equation : ∀ p ∈ ball a₀ δ ×ˢ ball 0 δ, ∀ t ∈ ball 0 T,
    HasDerivAt (fun u ↦ F (p, u)) (verticalField law p.1 (F (p, t)) p.2) t

#print axioms verticalField
#print axioms IsTimeOneFlow

end HodgeLean.Foundations.Library.Families.RelativeFibreExpTimeOne
