module

public import HodgeLean.Foundations.Program.PeriodDomainGeometry

@[expose] public section

/-! # Intertwining finite exponentials with normalization -/
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
open HodgeBlocks

/-- Normalizing a subspace after exponential action is exponential action
by the conjugated endomorphism on the normalized subspace.
Source: Schmid, Invent. Math. 22 (1973), §8, normalization in (8.16);
the finite exponential commutes with linear conjugation. -/
theorem boundary_expNil_map_conjugate
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)) (N : Module.End ℂ (ℂ ⊗[ℚ] V))
    (c : ℂ) (W : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    (W.map (e1_expNil (c • N))).map g.toLinearMap =
      (W.map g.toLinearMap).map
        (e1_expNil (c • (g.toLinearMap * N * g.symm.toLinearMap))) := by
  have hconj : g.conj (c • N) = c • (g.toLinearMap * N * g.symm.toLinearMap) := by
    rw [map_smul]
    congr 1
  have heq : g.toLinearMap ∘ₗ e1_expNil (c • N) =
      e1_expNil (c • (g.toLinearMap * N * g.symm.toLinearMap)) ∘ₗ g.toLinearMap := by
    rw [← hconj, PeriodDomainGeometryDist_expNil_conj]
    apply LinearMap.ext
    intro x
    simp [LinearEquiv.conj_apply_apply]
  rw [← Submodule.map_comp, ← Submodule.map_comp, heq]

#print axioms boundary_expNil_map_conjugate
end HodgeLean.Foundations.Program
