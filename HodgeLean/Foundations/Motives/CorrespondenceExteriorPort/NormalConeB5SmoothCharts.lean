module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Charts

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff

theorem a3b5_holChart_of_analyticAt_nonprojective
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {r c : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin c → ℂ)))
    (a : ComplexPoint X) (ha : a ∈ e.source)
    (he : AnalyticAt ℂ ((localChart X d a).symm.trans e)
      (localChart X d a a)) :
    ∃ (U : Set (ComplexPoint X)) (hU : IsOpen U), a ∈ U ∧
      a3b4_IsHolChart X.hom (e.restrOpen U hU) := by
  have hc : ContMDiffAt 𝓘(ℂ, Fin d → ℂ)
      𝓘(ℂ, (Fin r → ℂ) × (Fin c → ℂ)) ω e a := by
    rw [contMDiffAt_iff]
    refine ⟨e.continuousAt ha, ?_⟩
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
      modelWithCornersSelf_coe, Set.range_id]
    exact he.contDiffAt.contDiffWithinAt
  obtain ⟨V, hVa, hV⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hc
  obtain ⟨U, hUV, hU, haU⟩ := mem_nhds_iff.mp hVa
  have hsource : (e.restrOpen U hU).source ⊆ V := by
    rw [e.restrOpen_source]
    exact Set.inter_subset_right.trans hUV
  have hprod := (contMDiffOn_prod_module_iff e).mp (hV.mono hsource)
  refine ⟨U, hU, haU, ?_, ?_⟩
  · intro j
    apply (f4_isHolFun_iff_contMDiffOn X d
      (fun y => (e y).1 j) (e.restrOpen U hU).open_source).2
    exact contMDiffOn_pi_module_iff.mp hprod.1 j
  · intro j
    apply (f4_isHolFun_iff_contMDiffOn X d
      (fun y => (e y).2 j) (e.restrOpen U hU).open_source).2
    exact contMDiffOn_pi_module_iff.mp hprod.2 j

#print axioms a3b5_holChart_of_analyticAt_nonprojective
end HodgeLean.Adapters
