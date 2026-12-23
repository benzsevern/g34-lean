module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionRadialDerivative

@[expose] public section

/-! # Exact transverse derivatives under original radial projection parametrizations -/
noncomputable section
open AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An original identity vertical derivative remains transverse under the
actual chart and normal-disk radial compressions, with its actual complex matrix.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4; Fulton, Intersection Theory, §7.1. -/
theorem projection_radial_transverse_normal_derivative
    {M : Type} [TopologicalSpace M] (n p r r' : ℕ)
    (Φ : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin (n + p) → ℂ)))
    (e : OpenPartialHomeomorph M ((Fin r' → ℂ) × (Fin (n + p) → ℂ)))
    (t : Fin r → ℂ) (a : Fin n → ℂ) (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (htrans : HasFDerivAt
      (fun v => (e (Φ.symm (t, v + Fin.append a (0 : Fin p → ℂ)))).2)
      (ContinuousLinearMap.id ℂ (Fin (n + p) → ℂ)) 0) :
    let A := a3b5_appendCoordinatesEquiv n p
    let b := OpenPartialHomeomorph.univBall (Fin.append a (0 : Fin p → ℂ)) δ
    let k := OpenPartialHomeomorph.univBall (0 : Fin p → ℂ) ρ
    ∃ B : Matrix (Fin (n + p)) (Fin (n + p)) ℂ, B.det ≠ 0 ∧
      HasFDerivAt (fun v => (e (Φ.symm
        (t, A ((A.symm (b v)).1, k (A.symm (b v)).2)))).2)
        (B.mulVecLin.toContinuousLinearMap : (Fin (n + p) → ℂ) →L[ℂ] (Fin (n + p) → ℂ)) 0 := by
  let A := a3b5_appendCoordinatesEquiv n p
  let b := OpenPartialHomeomorph.univBall (Fin.append a (0 : Fin p → ℂ)) δ
  let k := OpenPartialHomeomorph.univBall (0 : Fin p → ℂ) ρ
  let f := fun v => A ((A.symm (b v)).1, k (A.symm (b v)).2)
  obtain ⟨T, hT, hf⟩ := projection_radial_normal_derivative_injective n p a ρ δ hρ hδ
  have hcenter : A.symm (b 0) = (a, (0 : Fin p → ℂ)) := by
    rw [show b 0 = Fin.append a 0 from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact A.symm_apply_apply (a, 0)
  have hf0 : f 0 = Fin.append a (0 : Fin p → ℂ) := by
    change A ((A.symm (b 0)).1, k (A.symm (b 0)).2) = Fin.append a 0
    rw [hcenter, show k 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero _ _]
    rfl
  have hc : HasFDerivAt
      (fun v => (e (Φ.symm (t, v + Fin.append a (0 : Fin p → ℂ)))).2)
      (ContinuousLinearMap.id ℂ (Fin (n + p) → ℂ)) (f 0 - Fin.append a 0) := by
    rw [hf0, sub_self]
    exact htrans
  have hcomp := hc.comp 0 (hf.sub_const (Fin.append a (0 : Fin p → ℂ)))
  have hfinal : HasFDerivAt (fun v => (e (Φ.symm (t, f v))).2) T 0 := by
    simpa only [Function.comp_def, sub_add_cancel, ContinuousLinearMap.id_comp] using hcomp
  let B := complexMatrixOfContinuousLinearMap (n + p) T
  have hB : (B.mulVecLin.toContinuousLinearMap :
      (Fin (n + p) → ℂ) →L[ℂ] (Fin (n + p) → ℂ)) = T :=
    ContinuousLinearMap.ext (complexMatrixOfContinuousLinearMap_mulVec (n + p) T)
  refine ⟨B, complexMatrixOfContinuousLinearMap_det_ne_zero (n + p) T hT, ?_⟩
  change HasFDerivAt (fun v => (e (Φ.symm (t, f v))).2)
    (B.mulVecLin.toContinuousLinearMap : (Fin (n + p) → ℂ) →L[ℂ] (Fin (n + p) → ℂ)) 0
  rw [hB]
  exact hfinal

end HodgeLean.Foundations.Motives
