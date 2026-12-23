module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPeriodCoordinateMaps
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryHeterogeneousGraphCharts

@[expose] public section

noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

/-- The matrix indexing of the period coordinate as a linear equivalence. -/
def boundary_periodMatrixEquiv (n : ℕ) :
    (Fin (n ^ 2) → ℂ) ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := wtr_toMat n
  invFun := fun M k => let p := finProdFinEquiv.symm (Fin.cast (sq n) k); M p.1 p.2
  left_inv := by
    intro z; funext k
    change z (Fin.cast (sq n).symm (finProdFinEquiv
      (finProdFinEquiv.symm (Fin.cast (sq n) k)))) = z k
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv := by intro M; ext i j; simp [wtr_toMat]
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- The literal period matrix as a continuous graph coordinate. -/
def boundary_periodHomEquiv (n : ℕ) :
    (Fin (n ^ 2) → ℂ) ≃L[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
  ((boundary_periodMatrixEquiv n).trans
    ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toLinearEquiv.trans
      LinearMap.toContinuousLinearMap)).toContinuousLinearEquiv

/-- Splitting the two literal coordinate blocks. -/
def boundary_periodSplit (n : ℕ) :
    (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) × (Fin n → ℂ) :=
  ({ toFun := fun v => (fun i => v (.inl i), fun i => v (.inr i))
     invFun := fun v k => Sum.elim v.1 v.2 k
     left_inv := by intro v; funext k; cases k <;> rfl
     right_inv := by intro v; rfl
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } : _ ≃ₗ[ℂ] _).toContinuousLinearEquiv

/-- The specified period frame is the ordinary graph in the two blocks. -/
theorem boundary_periodSplit_frame (n : ℕ) (τ : Fin (n ^ 2) → ℂ) :
    (boundary_periodSplit n).toContinuousLinearMap.comp (boundary_standardPeriodFrame n τ) =
      boundary_graphInclusion (boundary_periodHomEquiv n τ) := by
  ext v k <;> rfl

/-- The explicit inverse period coordinate is the marked graph transition. -/
theorem boundary_inversePeriodCoordinates_graph {n : ℕ} {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (e : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) × Q)
    (b : ((Fin n → ℂ) →L[ℂ] Q) ≃L[ℂ] (Fin (n ^ 2) → ℂ))
    (H : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n ⊕ Fin n → ℂ))
    (τ : Fin (n ^ 2) → ℂ) :
    boundary_inversePeriodCoordinates e b H τ =
      b (boundary_betweenGraphCharts
        (((boundary_periodSplit n).symm.trans H.symm).trans e).toContinuousLinearMap
        (boundary_periodHomEquiv n τ)) := by
  unfold boundary_inversePeriodCoordinates
  congr 1
  have hf := boundary_periodSplit_frame n τ
  have ht : (boundary_standardPeriodFrame n τ) =
      (boundary_periodSplit n).symm.toContinuousLinearMap.comp
        (boundary_graphInclusion (boundary_periodHomEquiv n τ)) := by
    apply ContinuousLinearMap.ext
    intro v
    have hh := congrArg (fun f : (Fin n → ℂ) →L[ℂ] _ =>
      (boundary_periodSplit n).symm (f v)) hf
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hh
  simp only [boundary_frameGraph, boundary_betweenGraphCharts,
    ContinuousLinearMap.comp_assoc, ht]
  rfl

#print axioms boundary_periodSplit_frame
end HodgeLean.Foundations.Program
