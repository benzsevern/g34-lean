module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCycles

@[expose] public section

/-! # Rational sums of supported component classes
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace Classical
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The analytically closed support of an actual rational cycle. -/
def rationalCycleClosedSupport
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (γ : AlgebraicCycle X.left ℚ) : Closeds (ComplexPoint X) :=
  ⟨a3b4_cycleSupport X.hom γ, a3b4a_classSupport_isClosed X.hom γ⟩


/-- Each nonzero cycle component has support contained in the whole cycle support. -/
theorem component_le_rationalCycleClosedSupport
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (γ : AlgebraicCycle X.left ℚ) (x : X.left) (hx : γ x ≠ 0) :
    cycleComponentAnalyticClosedSupport X x ≤ rationalCycleClosedSupport X γ := by
  intro a ha
  change a.underlying ∈ closure {x} at ha
  change a.underlying ∈ ⋃ ξ ∈ γ.support, closure {ξ}
  exact Set.mem_iUnion₂.mpr ⟨x, hx, ha⟩


/-- One coefficient-weighted component class in the support of a rational cycle. -/
def rationalCycleSupportedSummand
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (γ : AlgebraicCycle X.left ℚ)
    (z : {z : X.left // Order.coheight z = c}) :
    RelativeCohomology ℚ (neighborhoodSupportComplementPair
      (Set.univ : Set (ComplexPoint X)) (rationalCycleClosedSupport X γ)) (2 * c) :=
    if hz : γ z.1 = 0 then 0 else
      γ z.1 • relativeCohomologyMap ℚ (2 * c)
        (neighborhoodSupportEnlargePairMap Set.univ
          (SetLike.coe_subset_coe.mpr (component_le_rationalCycleClosedSupport X γ z.1 hz)))
        (supportedSingularClass X (cycleComponentAnalyticClosedSupport X z.1) (2 * c)
          (cycleComponentSupportedInjectiveClass X z.1 z.2))


/-- The codimension component of a rational cycle, with every component class
enlarged to the analytic support of the whole cycle. -/
def rationalCycleSupportedClass
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (γ : AlgebraicCycle X.left ℚ) :
    RelativeCohomology ℚ (neighborhoodSupportComplementPair
      (Set.univ : Set (ComplexPoint X)) (rationalCycleClosedSupport X γ)) (2 * c) :=
  ∑ᶠ z, rationalCycleSupportedSummand X c γ z


/-- Forgetting support of the rational supported sum is the actual cycle-class map. -/
theorem rationalCycleSupportedClass_realization
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (γ : AlgebraicCycle X.left ℚ) :
    supportedRelativeToField X (rationalCycleClosedSupport X γ) (2 * c)
      (rationalCycleSupportedClass X c γ) = ccm3_cycleClass X c γ := by
  unfold rationalCycleSupportedClass rationalCycleSupportedSummand
  rw [(supportedRelativeToField X (rationalCycleClosedSupport X γ) (2 * c)).map_finsum]
  · unfold ccm3_cycleClass
    apply finsum_congr
    intro z
    by_cases hz : γ z.1 = 0
    · rw [dite_eq_left hz, map_zero, hz, zero_smul]
    · rw [dite_eq_right hz, map_rat_smul]
      exact congrArg (fun v : HQ X (2 * c) => γ z.1 • v)
        (supportedRelativeToField_enlarge X
          (component_le_rationalCycleClosedSupport X γ z.1 hz) (2 * c)
          (cycleComponentSupportedInjectiveClass X z.1 z.2))
  · letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
    exact (γ.finite_support.preimage (Set.injOn_of_injective Subtype.val_injective)).subset
      (fun z hz hzero => hz (by simp only [hzero, dite_eq_left]))

/-- The supported component sum has finite support with its original coefficients. -/
theorem rationalCycleSupportedSummand_finite
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (γ : AlgebraicCycle X.left ℚ) :
    Function.HasFiniteSupport (rationalCycleSupportedSummand X c γ) := by
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  exact (γ.finite_support.preimage (Set.injOn_of_injective Subtype.val_injective)).subset
    (fun z hz hzero => hz (by simp only [rationalCycleSupportedSummand, hzero, dite_eq_left]))

#print axioms rationalCycleSupportedClass_realization
end HodgeLean.Foundations.Motives
