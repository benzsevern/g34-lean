module

public import HodgeLean.Foundations.HodgeGroupAlgebraicDefs

public section

/-! # Proofs of transport along a linear equivalence -/

open scoped TensorProduct

namespace HodgeLean.Foundations.HodgeGroupTransportProofs

variable {V V' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
  (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (hH : DirectSum.IsInternal H)
  (H' : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V')) (hH' : DirectSum.IsInternal H')

/-- Proof of `circleAction_map_equiv`.
Source: bookkeeping: shown here on each piece. -/
theorem circleAction_map_equiv_aux
    (u : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V'))
    (hu : ∀ pq, H' pq = (H pq).map u.toLinearMap) (z : Circle) :
    g2_circleAction H' hH' z = u.conj (g2_circleAction H hH z) := by
  apply linearMap_ext_of_isInternal hH'
  rintro ⟨p, q⟩ y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp (hu (p, q) ▸ hy)
  change u x ∈ H' (p, q) at hy
  change g2_circleAction H' hH' z (u x) = u.conj (g2_circleAction H hH z) (u x)
  rw [g2_circleAction_apply_of_mem H' hH' z hy, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply, g2_circleAction_apply_of_mem H hH z hx, map_smul]

/-- Proof of `gradingOperator_map_equiv`.
Source: bookkeeping: shown here on each piece. -/
theorem gradingOperator_map_equiv_aux
    (u : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V'))
    (hu : ∀ pq, H' pq = (H pq).map u.toLinearMap) :
    gradingOperator H' hH' = u.conj (gradingOperator H hH) := by
  apply linearMap_ext_of_isInternal hH'
  rintro ⟨p, q⟩ y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp (hu (p, q) ▸ hy)
  change u x ∈ H' (p, q) at hy
  change gradingOperator H' hH' (u x) = u.conj (gradingOperator H hH) (u x)
  rw [gradingOperator_apply_of_mem H' hH' hy, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply, gradingOperator_apply_of_mem H hH hx, map_smul]

/-- Proof of `hodgeGroup_map_basis`.
Source: bookkeeping: shown here from the matrices of the circle. -/
theorem hodgeGroup_map_basis_aux {n : ℕ} (e : V ≃ₗ[ℚ] V') (b : Module.Basis (Fin n) ℚ V)
    (hu : ∀ pq, H' pq = (H pq).map (e.toLinearMap.baseChange ℂ)) :
    g2_hodgeGroup H' hH' (b.map e) = g2_hodgeGroup H hH b := by
  let u := e.baseChange ℚ ℂ V V'
  let bC := Algebra.TensorProduct.basis ℂ b
  have hb : Algebra.TensorProduct.basis ℂ (b.map e) = bC.map u := by
    apply DFunLike.ext
    intro i
    simp only [bC, u, Module.Basis.map_apply, Algebra.TensorProduct.basis_apply,
      LinearEquiv.baseChange_tmul]
  have hmat (z : Circle) :
      LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ (b.map e))
        (Algebra.TensorProduct.basis ℂ (b.map e)) (g2_circleAction H' hH' z) =
      LinearMap.toMatrix bC bC (g2_circleAction H hH z) := by
    rw [hb, circleAction_map_equiv_aux H hH H' hH' u hu z,
      LinearMap.toMatrix_map_right, LinearMap.toMatrix_map_left]
    apply congrArg (LinearMap.toMatrix bC bC)
    apply LinearMap.ext
    intro x
    change u.symm (u.conj (g2_circleAction H hH z) (u x)) = g2_circleAction H hH z x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have himage : g2_circleImage H' hH' (b.map e) = g2_circleImage H hH b := by
    ext g
    simp only [g2_circleImage, Set.mem_ofPred_eq, hmat, bC]
  unfold g2_hodgeGroup
  rw [himage]

end HodgeLean.Foundations.HodgeGroupTransportProofs
