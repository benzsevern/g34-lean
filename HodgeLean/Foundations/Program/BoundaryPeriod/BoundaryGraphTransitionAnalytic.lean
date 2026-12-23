module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryGraphTransition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section

/-! # Holomorphic changes between marked Grassmannian graph charts -/
noncomputable section
namespace HodgeLean.Foundations.Program
variable {P Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- Graph inclusion depends holomorphically on the graph coordinate.
Source: Griffiths--Harris, ch. 1, §5. -/
theorem boundary_graphInclusion_analytic (X : P →L[ℂ] Q) :
    AnalyticAt ℂ (boundary_graphInclusion (P := P) (Q := Q)) X := by
  have h := (analyticAt_const (v := ContinuousLinearMap.inl ℂ P Q)).add
    (((ContinuousLinearMap.compL ℂ P Q (P × Q))
      (ContinuousLinearMap.inr ℂ P Q)).analyticAt X)
  convert! h using 1
  ext Y v <;> simp [boundary_graphInclusion]

/-- Marked graph transitions are holomorphic precisely where the head is
invertible. This statement applies to any fixed complex marking.
Source: G34 v1.5, Theorem 6.2 and Proposition 8.5; holomorphic graph charts. -/
theorem boundary_graphTransition_analytic (g : (P × Q) →L[ℂ] P × Q) (X : P →L[ℂ] Q)
    (h : IsUnit (boundary_graphHead g X)) :
    AnalyticAt ℂ (boundary_graphTransition g) X := by
  have hframe := boundary_graphInclusion_analytic X
  have hg := (((ContinuousLinearMap.compL ℂ P (P × Q) (P × Q)) g).analyticAt _).comp hframe
  have hp := (((ContinuousLinearMap.compL ℂ P (P × Q) P)
    (ContinuousLinearMap.fst ℂ P Q)).analyticAt _).comp hg
  have hq := (((ContinuousLinearMap.compL ℂ P (P × Q) Q)
    (ContinuousLinearMap.snd ℂ P Q)).analyticAt _).comp hg
  have hinv := (analyticOnNhd_inverse (𝕜 := ℂ) _ h).comp hp
  exact ((ContinuousLinearMap.compL ℂ P P Q).analyticAt_bilinear _).comp₂ hq hinv

#print axioms boundary_graphInclusion_analytic
#print axioms boundary_graphTransition_analytic
end HodgeLean.Foundations.Program
