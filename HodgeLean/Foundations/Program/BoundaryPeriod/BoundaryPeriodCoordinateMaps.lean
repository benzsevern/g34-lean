module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryFrameGraph
public import HodgeLean.Papers.WeilTransferDefs

@[expose] public section

/-! # Explicit period frames and inverse coordinate maps in every rank -/
noncomputable section
namespace HodgeLean.Foundations.Program
open HodgeLean.Papers

/-- The literal graph frame for the retained matrix coordinate convention.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5. -/
def boundary_standardPeriodFrame (n : ℕ) (τ : Fin (n ^ 2) → ℂ) :
    (Fin n → ℂ) →L[ℂ] (Fin n ⊕ Fin n → ℂ) :=
  (LinearMap.pi (fun k : Fin n ⊕ Fin n ↦ match k with
    | .inl j => (LinearMap.proj j : (Fin n → ℂ) →ₗ[ℂ] ℂ)
    | .inr j => (LinearMap.proj j).comp (Matrix.toLin' (wtr_toMat n τ)))).toContinuousLinearMap

set_option maxHeartbeats 400000 in
/-- The graph plane in one fixed eight-dimensional complex marking.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5,
Grassmannian graph charts; van Geemen, LNM 1594, §§5.7--5.10. -/
def boundary_periodPlane (τ : Fin (4 ^ 2) → ℂ) :
    Submodule ℂ (Fin 4 ⊕ Fin 4 → ℂ) :=
  LinearMap.range (LinearMap.pi (fun k : Fin 4 ⊕ Fin 4 ↦
    match k with
    | .inl j => (LinearMap.proj j : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
    | .inr j => (LinearMap.proj j).comp (Matrix.toLin' (HodgeLean.Papers.wtr_toMat 4 τ))))

example (τ : Fin (4 ^ 2) → ℂ) : Module.finrank ℂ (boundary_periodPlane τ) = 4 := by
  unfold boundary_periodPlane
  rw [LinearMap.finrank_range_of_inj]
  · simp only [Module.finrank_pi, Fintype.card_fin]
  · intro x y h
    funext j
    exact congrArg (fun v : Fin 4 ⊕ Fin 4 → ℂ ↦ v (.inl j)) h

/-- In rank four this is the period plane with its literal coordinates. -/
theorem boundary_standardPeriodFrame_range (τ : Fin (4 ^ 2) → ℂ) :
    LinearMap.range (boundary_standardPeriodFrame 4 τ).toLinearMap =
      boundary_periodPlane τ := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨v, ?_⟩
    funext k
    cases k <;> simp [boundary_standardPeriodFrame, LinearMap.pi_apply]
  · rintro _ ⟨v, rfl⟩
    refine ⟨v, ?_⟩
    funext k
    cases k <;> simp [boundary_standardPeriodFrame, LinearMap.pi_apply]

/-- Undo the positive exponential and original marking, then normalize the
head in the fixed frame splitting. This specifies the inverse coordinates
as a function on the entire target coordinate space.
Source: G34 v1.5, Proposition 8.5; Schmid (4.12). -/
def boundary_inversePeriodCoordinates {n : ℕ} {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (e : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) × Q)
    (b : ((Fin n → ℂ) →L[ℂ] Q) ≃L[ℂ] (Fin (n ^ 2) → ℂ))
    (H : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n ⊕ Fin n → ℂ))
    (τ : Fin (n ^ 2) → ℂ) : Fin (n ^ 2) → ℂ :=
  b (boundary_frameGraph
    ((ContinuousLinearMap.fst ℂ (Fin n → ℂ) Q).comp e.toContinuousLinearMap)
    ((ContinuousLinearMap.snd ℂ (Fin n → ℂ) Q).comp e.toContinuousLinearMap)
    (H.symm.toContinuousLinearMap.comp (boundary_standardPeriodFrame n τ)))

#print axioms boundary_periodPlane
#print axioms boundary_standardPeriodFrame_range
#print axioms boundary_inversePeriodCoordinates
end HodgeLean.Foundations.Program
