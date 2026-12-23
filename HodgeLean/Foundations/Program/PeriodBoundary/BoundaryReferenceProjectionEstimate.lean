module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoChart
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProjectionPerturbation

@[expose] public section


/-! # Projection estimates in the retained reference marking -/
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {H : Type*} [AddCommGroup H] [Module ℚ H] [Module.Finite ℚ H]
local notation "EV" => EuclideanSpace ℂ (Fin (Module.finrank ℂ (ℂ ⊗[ℚ] H)))

/-- Fixed-reference subspace projections obey the same change-of-marking
gap bound as Hilbert subspaces, with the original Euclidean marking.
Source: Kato, Perturbation Theory for Linear Operators, ch. I, §4;
Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_reference_projection_gap_map
    (U W : Submodule ℂ (ℂ ⊗[ℚ] H))
    (g : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H)) :
    ‖d1b_proj (U.map g.toLinearMap) - d1b_proj (W.map g.toLinearMap)‖ ≤
      2 * ‖PeriodDomainGeometryGeo_theta H g.toLinearMap‖ *
        ‖PeriodDomainGeometryGeo_theta H g.symm.toLinearMap‖ *
        ‖d1b_proj U - d1b_proj W‖ := by
  let T : EV ≃L[ℂ] EV :=
    ((d1b_euclid H).symm.trans (g.trans (d1b_euclid H))).toContinuousLinearEquiv
  have hT : (T : EV →L[ℂ] EV) = PeriodDomainGeometryGeo_theta H g.toLinearMap := by
    ext x
    rfl
  have hTi : (T.symm : EV →L[ℂ] EV) = PeriodDomainGeometryGeo_theta H g.symm.toLinearMap := by
    ext x
    rfl
  have hmap (K : Submodule ℂ (ℂ ⊗[ℚ] H)) :
      (K.map (d1b_euclid H).toLinearMap).map T.toLinearMap =
        (K.map g.toLinearMap).map (d1b_euclid H).toLinearMap := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    apply congrArg (fun f : (ℂ ⊗[ℚ] H) →ₗ[ℂ] EV ↦ K.map f)
    apply LinearMap.ext
    intro x
    change (d1b_euclid H) (g ((d1b_euclid H).symm ((d1b_euclid H) x))) =
      (d1b_euclid H) (g x)
    rw [LinearEquiv.symm_apply_apply]
  have h := boundary_projection_gap_map_linearEquiv
    (U.map (d1b_euclid H).toLinearMap) (W.map (d1b_euclid H).toLinearMap) T
  simpa only [hmap U, hmap W, hT, hTi, d1b_proj] using h

#print axioms boundary_reference_projection_gap_map
end HodgeLean.Foundations.Program
