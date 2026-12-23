module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryFrameGraphAlgebra
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPeriodCoordinateMaps

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program

 theorem boundary_standardPeriodFrame_injective {n : ℕ} (τ : Fin (n ^ 2) → ℂ) :
    Function.Injective (boundary_standardPeriodFrame n τ) := by
  intro v w h
  funext j
  exact congrFun h (.inl j)

 theorem boundary_inversePeriodCoordinates_of_range {n : ℕ} {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    (e : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) × Q)
    (b : ((Fin n → ℂ) →L[ℂ] Q) ≃L[ℂ] (Fin (n ^ 2) → ℂ))
    (H : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n ⊕ Fin n → ℂ))
    (r : (Fin n → ℂ) →L[ℂ] (Fin n ⊕ Fin n → ℂ)) (τ : Fin (n ^ 2) → ℂ)
    (hr : (LinearMap.range r.toLinearMap).map H.toLinearMap =
      LinearMap.range (boundary_standardPeriodFrame n τ).toLinearMap)
    (hh : IsUnit (((ContinuousLinearMap.fst ℂ (Fin n → ℂ) Q).comp e.toContinuousLinearMap).comp r)) :
    boundary_inversePeriodCoordinates e b H τ = b (boundary_frameGraph
      ((ContinuousLinearMap.fst ℂ (Fin n → ℂ) Q).comp e.toContinuousLinearMap)
      ((ContinuousLinearMap.snd ℂ (Fin n → ℂ) Q).comp e.toContinuousLinearMap) r) := by
  let p := (ContinuousLinearMap.fst ℂ (Fin n → ℂ) Q).comp e.toContinuousLinearMap
  let q := (ContinuousLinearMap.snd ℂ (Fin n → ℂ) Q).comp e.toContinuousLinearMap
  let f := H.symm.toContinuousLinearMap.comp (boundary_standardPeriodFrame n τ)
  have hf : LinearMap.range f.toLinearMap = LinearMap.range r.toLinearMap := by
    rw [show f.toLinearMap = H.symm.toLinearMap.comp
      (boundary_standardPeriodFrame n τ).toLinearMap from rfl, LinearMap.range_comp, ← hr,
      ← Submodule.map_comp]
    simp
  have hinj : Function.Injective f := H.symm.injective.comp
    (boundary_standardPeriodFrame_injective τ)
  exact congrArg b (boundary_frameGraph_eq_of_range p q f r hf
    (boundary_frame_head_unit_of_range p f r hf hinj hh) hh)

#print axioms boundary_inversePeriodCoordinates_of_range
end HodgeLean.Foundations.Program
