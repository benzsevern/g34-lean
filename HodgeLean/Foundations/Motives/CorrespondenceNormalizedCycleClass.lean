module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalizedCycleGerms
public import HodgeLean.Foundations.Motives.CorrespondenceSupportForgetting

@[expose] public section

/-! # Normalized relative classes and rational cycle realization
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace Classical
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- A normalized relative cycle class is the supported rational component sum. -/
theorem normalized_cycle_supported_comparison
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (γ : AlgebraicCycle X.left ℚ) (c : ℕ)
    (hc : ∀ ξ ∈ γ.support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom γ)ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass X.hom γ c β) :
    relativeCohomologyMap ℚ (2 * c)
      (a3b4_neighborhoodPairMap Set.univ (a3b4_cycleSupport X.hom γ)) β =
      rationalCycleSupportedClass X c γ := by
  apply cycle_supported_eq_of_germs_off_boundary X γ c hc
    (a3b4a_classRegularBoundary X.hom γ c)
    (a3b4a_classRegularBoundary_le X.hom γ c)
    (a3b4a_classRegularBoundary_coheight X.hom γ c hc)
  intro a haγ haB
  obtain ⟨x, hcoeff, hx, haS, hreg, hother⟩ :=
    a3b4a_classRegularBoundary_unique_component X.hom γ c hc a.underlying haγ haB
  have ha : a ∈ cycleComponentSmoothSupportAmbientOpen X x := by
    change a.underlying ∉ reducedClosedSingularRemainder X.hom ⟨closure {x}, isClosed_closure⟩
    exact hreg
  exact (normalized_cycle_germ_eq_component X γ c x hcoeff hx a ha haS hother β hβ).trans
    (rationalCycleSupportedClass_germ_eq_summand X c γ x hx a hother).symm

/-- Forgetting support of a normalized relative class gives the actual rational cycle class. -/
theorem normalized_cycle_field_comparison
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (γ : AlgebraicCycle X.left ℚ) (c : ℕ)
    (hc : ∀ ξ ∈ γ.support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom γ)ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass X.hom γ c β) :
    supportedRelativeToField X (rationalCycleClosedSupport X γ) (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap Set.univ (a3b4_cycleSupport X.hom γ)) β) =
      ccm3_cycleClass X c γ := by
  rw [normalized_cycle_supported_comparison X γ c hc β hβ,
    rationalCycleSupportedClass_realization]

/-- The ordinary singular image of a normalized cycle class realizes as the
actual rational sheaf cycle class. -/
theorem normalized_cycle_absolute_comparison
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (γ : AlgebraicCycle X.left ℚ) (c : ℕ)
    (hc : ∀ ξ ∈ γ.support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom γ)ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass X.hom γ c β) :
    singularToFieldCohomology ℚ X (2 * c)
      (relativeCohomologyToAbsolute ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) (a3b4_cycleSupport X.hom γ)ᶜ)
        (2 * c) β) = ccm3_cycleClass X c γ := by
  have h := normalized_cycle_field_comparison X γ c hc β hβ
  change singularToFieldCohomology ℚ X (2 * c)
    (cohomologyMap ℚ (2 * c)
      (TopCat.ofHom ⟨(Homeomorph.Set.univ (ComplexPoint X)).symm,
        (Homeomorph.Set.univ (ComplexPoint X)).symm.continuous⟩)
      (relativeCohomologyToAbsolute ℚ
        (neighborhoodSupportComplementPair Set.univ (a3b4_cycleSupport X.hom γ)) (2 * c)
        (relativeCohomologyMap ℚ (2 * c)
          (a3b4_neighborhoodPairMap Set.univ (a3b4_cycleSupport X.hom γ)) β))) = _ at h
  have hr := relativeCohomologyToAbsolute_univ_restriction ℚ (TopCat.of (ComplexPoint X))
    (a3b4_cycleSupport X.hom γ) (2 * c) β
  exact (congrArg (singularToFieldCohomology ℚ X (2 * c)) hr).symm.trans h

end HodgeLean.Foundations.Motives
