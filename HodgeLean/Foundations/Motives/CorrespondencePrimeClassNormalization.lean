module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalizedPrimeClass
public import HodgeLean.Adapters.NormalConeB4aClassExistsPure
public import HodgeLean.Adapters.IntersectionProductMoving

@[expose] public section

/-! # The actual supported prime class satisfies cycle normalization
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters Classical
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The ambient supported comparison recovers the original supported class on the universal neighborhood. -/
theorem supported_comparison_univ_restriction (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (n : ℕ) (u : H_[S]^n(X; ℚ)) :
    relativeCohomologyMap ℚ n (a3b4_neighborhoodPairMap Set.univ (S : Set (ComplexPoint X)))
        (ccm16_supportedComparison X S n u) = supportedSingularClass X S n u := by
  change (ccm16_pairTransport (TopCat.of (ComplexPoint X)) (S : Set (ComplexPoint X)) n).symm
    ((ccm16_pairTransport (TopCat.of (ComplexPoint X)) (S : Set (ComplexPoint X)) n)
      (supportedSingularClass X S n u)) = _
  exact LinearEquiv.symm_apply_apply _ _

/-- A normalized prime class is the actual supported component class under the retained comparison. -/
theorem exists_normalized_actual_prime (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (x : X.left) (hx : Order.coheight x = c) :
    ∃ β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
        (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))ᶜ) (2 * c),
      a3b4_IsCycleClass X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)) c β ∧
      HEq β (ccm16_supportedComparison X (cycleComponentAnalyticClosedSupport X x) (2 * c)
        (cycleComponentSupportedInjectiveClass X x hx)) := by
  have hc : ∀ ξ ∈ (Function.locallyFinsuppWithin.single x (1 : ℚ) :
      AlgebraicCycle X.left ℚ).support, (c : ℕ∞) ≤ Order.coheight ξ := by
    intro ξ hξ
    exact ((a3m_single_mem_codimCycles X.left c x hx) ξ hξ).symm.le
  obtain ⟨β, hβ⟩ := a3b4a_cycleClass_exists_of_codimension X.hom
    (Function.locallyFinsuppWithin.single x (1 : ℚ)) c hc
  refine ⟨β, hβ, ?_⟩
  have h := normalized_prime_supported_comparison X c x hx β hβ
  have hres := supported_comparison_univ_restriction X
    (cycleComponentAnalyticClosedSupport X x) (2 * c)
    (cycleComponentSupportedInjectiveClass X x hx)
  have hs := prime_cycle_analytic_support X x
  clear hβ
  generalize hS : a3b4_cycleSupport X.hom
    (Function.locallyFinsuppWithin.single x (1 : ℚ)) = S at β h ⊢
  have hS' : S = cycleComponentSupport X x := hS.symm.trans hs
  clear hS
  subst S
  apply heq_of_eq
  apply a3b4a_classLocal_restrict_univ_injective (cycleComponentSupport X x) (2 * c)
  exact (eq_of_heq h).trans hres.symm

end HodgeLean.Foundations.Motives
