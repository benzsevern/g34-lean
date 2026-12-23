module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportGerms
public import HodgeLean.Foundations.Motives.CorrespondenceNormalSupportEnlargement

@[expose] public section

/-! # Germs of rational supported cycle classes
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace Classical
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- A weighted component summand has zero germ away from that component. -/
theorem rationalCycleSupportedSummand_germ_eq_zero
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (γ : AlgebraicCycle X.left ℚ)
    (z : {z : X.left // Order.coheight z = c})
    (a : ComplexPoint X) (ha : a ∉ cycleComponentAnalyticClosedSupport X z.1) :
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (rationalCycleClosedSupport X γ) (2 * c) ⊤ a (by trivial)
      (rationalCycleSupportedSummand X c γ z) = 0 := by
  by_cases hz : γ z.1 = 0
  · simp [rationalCycleSupportedSummand, hz, supportRelativeCohomologyGerm]
  · have h := enlarged_support_germ_eq_zero X
        (component_le_rationalCycleClosedSupport X γ z.1 hz) (2 * c) a ha
        (γ z.1 • supportedSingularClass X (cycleComponentAnalyticClosedSupport X z.1) (2 * c)
          (cycleComponentSupportedInjectiveClass X z.1 z.2))
    let F := relativeCohomologyMap ℚ (2 * c)
      (neighborhoodSupportEnlargePairMap (Set.univ : Set (ComplexPoint X))
        (SetLike.coe_subset_coe.mpr (component_le_rationalCycleClosedSupport X γ z.1 hz)))
    change supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (rationalCycleClosedSupport X γ) (2 * c) ⊤ a (by trivial)
      (F (γ z.1 • supportedSingularClass X (cycleComponentAnalyticClosedSupport X z.1) (2 * c)
        (cycleComponentSupportedInjectiveClass X z.1 z.2))) = 0 at h
    rw [F.map_smul] at h
    simpa only [rationalCycleSupportedSummand, dite_eq_right hz, F] using h

/-- Where only one component meets the point, the rational supported sum has
the germ of that component with its original coefficient. -/
theorem rationalCycleSupportedClass_germ_eq_summand
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (γ : AlgebraicCycle X.left ℚ) (x : X.left) (hx : Order.coheight x = c)
    (a : ComplexPoint X)
    (hother : ∀ y, γ y ≠ 0 → y ≠ x → a ∉ cycleComponentAnalyticClosedSupport X y) :
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (rationalCycleClosedSupport X γ) (2 * c) ⊤ a (by trivial)
      (rationalCycleSupportedClass X c γ) =
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (rationalCycleClosedSupport X γ) (2 * c) ⊤ a (by trivial)
      (rationalCycleSupportedSummand X c γ ⟨x, hx⟩) := by
  let T := TopCat.of (ComplexPoint X)
  let S := rationalCycleClosedSupport X γ
  let G := (((supportRelativeCohomologyToSheaf T S (2 * c)).app (Opposite.op ⊤)) ≫
    (supportRelativeCohomologySheaf T S (2 * c)).presheaf.germ ⊤ a (by trivial)).hom
  change G (∑ᶠ z, rationalCycleSupportedSummand X c γ z) =
    G (rationalCycleSupportedSummand X c γ ⟨x, hx⟩)
  rw [G.map_finsum (rationalCycleSupportedSummand_finite X c γ)]
  refine finsum_eq_single
    (fun z : {z : X.left // Order.coheight z = c} => G (rationalCycleSupportedSummand X c γ z))
    ⟨x, hx⟩ ?_
  intro z hz
  by_cases hγ : γ z.1 = 0
  · simp [rationalCycleSupportedSummand, hγ]
  · have hzx : z.1 ≠ x := fun h => hz (Subtype.ext h)
    exact rationalCycleSupportedSummand_germ_eq_zero X c γ z a (hother z.1 hγ hzx)

end HodgeLean.Foundations.Motives
