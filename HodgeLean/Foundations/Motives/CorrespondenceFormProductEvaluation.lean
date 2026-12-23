module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamFormProduct

@[expose] public section

/-! # Multiplication preserves vanishing in an actual holomorphic chart
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
attribute [local instance] chartFieldModule chartFieldTower

/-- Multiplying a form with zero coordinate evaluation by any form preserves that zero evaluation. -/
theorem chartEvaluationHolo_formProduct_zero_right (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ) (z : ComplexPoint X)
    (y : ↥(chartSectionDomain X d U z)) (p q : ℕ)
    (a : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) p)
    (b : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) q)
    (hb : chartEvaluationHolo X d U z q b y = 0) :
    chartEvaluationHolo X d U z (p + q)
      (deRhamFormProduct (OpenHolomorphicFunctions X d U) p q a b) y = 0 := by
  let A := OpenHolomorphicFunctions X d U
  have ha : a ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A p)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
      obtain ⟨m, rfl⟩ := ha
      obtain ⟨hm, hzero⟩ := laneB_vanish_ιMulti_mul X d U z y q p m ⟨b.2, hb⟩
      have he : deRhamFormProduct A p q (exteriorPower.ιMulti A p m) b =
          (⟨_, hm⟩ : Algebra.DeRham.Form ℂ A (p + q)) := by
        apply Subtype.ext
        change (exteriorPower.ιMulti A p m : Algebra.DeRham.ExtAlg ℂ A) *
          (b : Algebra.DeRham.ExtAlg ℂ A) = _
        rw [exteriorPower.ιMulti_apply_coe]
      rw [he]
      exact hzero
  | zero => simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply]
  | add a c _ _ ha hc =>
      rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, ha, hc, zero_add]
  | smul c a _ ha =>
      rw [map_smul, LinearMap.smul_apply, map_smul, chartFieldModule_smul_apply, ha, smul_zero]

end HodgeLean.Foundations.Motives
