module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Defs
public import HodgeLean.Adapters.KleimanProductChartClass

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff

theorem a3b5_holChart_restr
    {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q] {r c : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin r → ℂ) × (Fin c → ℂ)))
    (he : a3b4_IsHolChart q e) (U : Set (ComplexPoint (Over.mk q))) (hU : IsOpen U) :
    a3b4_IsHolChart q (e.restrOpen U hU) := by
  have hsource : (e.restrOpen U hU).source ⊆ e.source := by
    rw [e.restrOpen_source]
    exact Set.inter_subset_left
  constructor
  · intro j
    exact anb_isHolFun_restrict _ hsource (he.1 j)
  · intro j
    exact anb_isHolFun_restrict _ hsource (he.2 j)

theorem a3b5_holChart_of_analyticAt
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {r c : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin c → ℂ)))
    (a : ComplexPoint X) (ha : a ∈ e.source)
    (he : AnalyticAt ℂ ((localChart X (dim X.left) a).symm.trans e)
      (localChart X (dim X.left) a a)) :
    ∃ (U : Set (ComplexPoint X)) (hU : IsOpen U), a ∈ U ∧
      a3b4_IsHolChart X.hom (e.restrOpen U hU) := by
  have hc : ContMDiffAt 𝓘(ℂ, Fin (dim X.left) → ℂ)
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
    apply (f4_isHolFun_iff_contMDiffOn X (dim X.left)
      (fun y => (e y).1 j) (e.restrOpen U hU).open_source).2
    exact contMDiffOn_pi_module_iff.mp hprod.1 j
  · intro j
    apply (f4_isHolFun_iff_contMDiffOn X (dim X.left)
      (fun y => (e y).2 j) (e.restrOpen U hU).open_source).2
    exact contMDiffOn_pi_module_iff.mp hprod.2 j

#print axioms a3b5_holChart_restr
#print axioms a3b5_holChart_of_analyticAt
end HodgeLean.Adapters
