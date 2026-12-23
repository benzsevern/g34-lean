module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoProj
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryReferenceProjectionEstimate

@[expose] public section


/-! # Local linear projection bounds for nilpotent perturbations -/
noncomputable section
open Topology
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {H : Type*} [AddCommGroup H] [Module ℚ H] [Module.Finite ℚ H]
local notation "MatH" => Fin (Module.finrank ℂ (ℂ ⊗[ℚ] H)) →
  Fin (Module.finrank ℂ (ℂ ⊗[ℚ] H)) → ℂ

/-- Nilpotent exponential perturbations of any fixed subspace change its
orthogonal projection by at most a constant times the matrix parameter
near zero. The subspace need not be a polarized Hodge step.
Source: Kato, Perturbation Theory for Linear Operators, §I.6.8;
Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_nilpotent_projection_local_bound
    (W : Submodule ℂ (ℂ ⊗[ℚ] H)) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ Y : MatH,
      IsNilpotent ((d1b_endCoord H).symm Y) → ‖Y‖ < r →
      ‖d1b_proj (W.map (e1_expNil ((d1b_endCoord H).symm Y))) - d1b_proj W‖ ≤ K * ‖Y‖ := by
  let P := d1b_proj W
  have hP : P * P = P := (Submodule.isIdempotentElem_starProjection _).eq
  have hdiff : DifferentiableAt ℝ
      (fun Y : MatH ↦ PeriodDomainGeometryGeo_projF H (P, Y)) 0 := by
    exact ((PeriodDomainGeometryGeo_contDiffAt_projF hP).differentiableAt one_ne_zero).comp 0
      ((differentiableAt_const P).prodMk differentiableAt_id)
  obtain ⟨K, hK⟩ := hdiff.isBigO_sub.bound
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hK
  have hzero : PeriodDomainGeometryGeo_projF H (P, 0) = P := by
    have hnil : IsNilpotent ((d1b_endCoord H).symm (0 : MatH)) := by
      rw [map_zero]
      exact ⟨1, by rw [pow_one]⟩
    simpa only [map_zero, PeriodDomainGeometryGeo_expNil_zero, Module.End.one_eq_id,
      Submodule.map_id] using (PeriodDomainGeometryGeo_proj_map_expNil W hnil).symm
  refine ⟨r, |K| + 1, hr, by positivity, ?_⟩
  intro Y hnil hY
  have h := hball (by simpa only [dist_zero_right] using hY)
  rw [hzero, sub_zero] at h
  rw [PeriodDomainGeometryGeo_proj_map_expNil W hnil]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (norm_nonneg Y))

#print axioms boundary_nilpotent_projection_local_bound

/-- After any fixed marking, small nilpotent chart coordinates control
the original reference subspace projection with an explicit marking factor.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27);
Kato, Perturbation Theory for Linear Operators, ch. I, §4. -/
theorem boundary_nilpotent_projection_marked_local_bound
    (W : Submodule ℂ (ℂ ⊗[ℚ] H)) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ (g : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H)) (Y : MatH),
      IsNilpotent ((d1b_endCoord H).symm Y) → ‖Y‖ < r →
      ‖d1b_proj ((W.map (e1_expNil ((d1b_endCoord H).symm Y))).map g.toLinearMap) -
        d1b_proj (W.map g.toLinearMap)‖ ≤
        2 * ‖PeriodDomainGeometryGeo_theta H g.toLinearMap‖ *
          ‖PeriodDomainGeometryGeo_theta H g.symm.toLinearMap‖ * K * ‖Y‖ := by
  obtain ⟨r, K, hr, hK, hb⟩ := boundary_nilpotent_projection_local_bound W
  refine ⟨r, K, hr, hK, ?_⟩
  intro g Y hnil hY
  have h := boundary_reference_projection_gap_map
    (W.map (e1_expNil ((d1b_endCoord H).symm Y))) W g
  exact h.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hb Y hnil hY)
      (by positivity : 0 ≤ 2 * ‖PeriodDomainGeometryGeo_theta H g.toLinearMap‖ *
        ‖PeriodDomainGeometryGeo_theta H g.symm.toLinearMap‖))

#print axioms boundary_nilpotent_projection_marked_local_bound
end HodgeLean.Foundations.Program
