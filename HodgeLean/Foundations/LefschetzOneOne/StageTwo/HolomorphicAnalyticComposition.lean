module

public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpace

@[expose] public section

/-! Analytic scalar composition in the actual reduced-space holomorphic function sheaf. -/
noncomputable section
set_option maxHeartbeats 200000
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Actual holomorphic functions remain holomorphic under scalar maps analytic at every retained value.
Source: Grauert--Remmert, Coherent Analytic Sheaves, §1.1.5, holomorphic composition. -/
theorem holomorphic_comp_analytic {T : Type} [TopologicalSpace T]
    (A : an_Atlas T) {U : Set T} (f : U → ℂ) (hf : A.IsHolFun f)
    (g : ℂ → ℂ) (hg : ∀ x : U, AnalyticAt ℂ g (f x)) :
    A.IsHolFun (fun x => g (f x)) := by
  intro x i hxi
  obtain ⟨N, hN, hxN, F, hF, heq⟩ := hf x i hxi
  have hx : f x = F ((A.chart i).toFun x) := heq x ⟨hxN, hxi⟩
  refine ⟨N, hN, hxN, fun z => g (F z), ?_, ?_⟩
  · have hga : AnalyticAt ℂ g (F ((A.chart i).toFun x)) := by rw [← hx]; exact hg x
    exact hga.comp hF
  · intro y hy
    exact congrArg g (heq y hy)

#print axioms holomorphic_comp_analytic
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
