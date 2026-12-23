module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedPrimeCupNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceDiagonalRealization
public import HodgeLean.Adapters.CycleClassDivisorProduct4
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorSupportForgetting

@[expose] public section

/-! # Realization of the normalized supported prime cup
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Forgetting support of the actual supported prime cup gives the component-class cup,
with any equality identifying the output degree. -/
theorem supported_prime_cup_absolute_degree
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p q : ℕ) (x y : X.left) (hx : Order.coheight x = p) (hy : Order.coheight y = q)
    (r : ℕ) (hr : 2 * p + 2 * q = r) :
    singularToFieldCohomology ℚ X r
      (relativeCohomologyToAbsolute ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
          ((cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y :
            Closeds (ComplexPoint X)) : Set (ComplexPoint X))ᶜ) r
        (ccm16_supportedComparison X
          (cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y) r
          (hr ▸ ccm16_supportedCup X (cycleComponentAnalyticClosedSupport X x)
            (cycleComponentAnalyticClosedSupport X y) (2 * p) (2 * q)
            (cycleComponentSupportedInjectiveClass X x hx)
            (cycleComponentSupportedInjectiveClass X y hy)))) =
      (cupProductOf X).cup hr
        (cycleComponentSheafClass X x hx) (cycleComponentSheafClass X y hy) := by
  subst r
  rw [ccm16_supportedComparison_forget,
    singularToFieldCohomology_rationalCohomologyLinearEquivSingular]
  exact ccm16_supportedCup_forget X
    (cycleComponentAnalyticClosedSupport X x) (cycleComponentAnalyticClosedSupport X y)
    (2 * p) (2 * q) (cycleComponentSupportedInjectiveClass X x hx)
    (cycleComponentSupportedInjectiveClass X y hy)

/-- The literal proper Serre intersection realizes as the cup of the actual prime classes. -/
theorem prime_intersection_realization_from_supported_cup
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p q : ℕ) (x y : X.left) (hx : Order.coheight x = p) (hy : Order.coheight y = q)
    (hxy : a3i_MeetProperly X.left x y) :
    ccm3_cycleClass X (p + q) (a3i_intersectPrime X.left x y) =
      (cupProductOf X).cup (by omega)
        (cycleComponentSheafClass X x hx) (cycleComponentSheafClass X y hy) := by
  let h : 2 * p + 2 * q = 2 * (p + q) := by omega
  obtain ⟨hS, hN⟩ := supported_prime_cup_intersection_normalized X p q h x y hx hy hxy
  have hreal := normalized_cycle_absolute_comparison X (a3i_intersectPrime X.left x y) (p + q)
    (fun ξ hξ => (proper_prime_intersection_support_coheight X.left x y hxy p q
      hx hy ξ hξ).symm.le) _ hN
  let β := ccm16_supportedComparison X
    (cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y)
    (2 * (p + q)) (h ▸ ccm16_supportedCup X (cycleComponentAnalyticClosedSupport X x)
      (cycleComponentAnalyticClosedSupport X y) (2 * p) (2 * q)
      (cycleComponentSupportedInjectiveClass X x hx) (cycleComponentSupportedInjectiveClass X y hy))
  have hforget := exterior_support_enlarge_absolute (TopCat.of (ComplexPoint X))
    (a3b4_cycleSupport X.hom (a3i_intersectPrime X.left x y))
    ((cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y :
      Closeds (ComplexPoint X)) : Set (ComplexPoint X)) hS (2 * (p + q)) β
  have key := (congrArg (singularToFieldCohomology ℚ X (2 * (p + q))) hforget).symm.trans hreal
  exact key.symm.trans (supported_prime_cup_absolute_degree X p q x y hx hy (2 * (p + q)) h)

end HodgeLean.Foundations.Motives
