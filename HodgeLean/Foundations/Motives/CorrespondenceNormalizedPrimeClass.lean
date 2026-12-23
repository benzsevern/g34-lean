module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedRealization

@[expose] public section

/-! # Normalized prime classes and the supported singular comparison
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace Classical
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- A normalized relative prime class is the supported singular component class,
after restriction to the universal neighborhood. -/
theorem normalized_prime_supported_comparison
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (x : X.left) (hx : Order.coheight x = c)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)) c β) :
    HEq (relativeCohomologyMap ℚ (2 * c)
      (a3b4_neighborhoodPairMap Set.univ
        (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))) β)
      (supportedSingularClass X (cycleComponentAnalyticClosedSupport X x) (2 * c)
        (cycleComponentSupportedInjectiveClass X x hx)) := by
  unfold a3b4_IsCycleClass at hβ
  have hs := prime_cycle_analytic_support X x
  generalize hS : a3b4_cycleSupport X.hom
    (Function.locallyFinsuppWithin.single x (1 : ℚ)) = S at β hβ ⊢
  have hS' : S = cycleComponentSupport X x := hS.symm.trans hs
  clear hS
  subst S
  apply heq_of_eq
  apply component_class_eq_of_normalization X c x hx
  intro r e hSe a hae haS hehol
  obtain ⟨V, hVe, hVo, haV, hnorm⟩ := hβ r e hSe a hae haS hehol
  rw [prime_cycle_analytic_multiplicity X x a haS, one_smul] at hnorm
  refine ⟨⟨V, hVo⟩, haV, hVe, ?_⟩
  exact (a3b4a_classLocal_restriction_comp (cycleComponentSupport X x)
    (Set.subset_univ V) (2 * c) β).trans hnorm

/-- Forgetting support of a normalized prime class gives its sheaf cycle class. -/
theorem normalized_prime_field_comparison
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (x : X.left) (hx : Order.coheight x = c)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)) c β) :
    singularToFieldCohomology ℚ X (2 * c)
      (cohomologyMap ℚ (2 * c)
        (TopCat.ofHom ⟨(Homeomorph.Set.univ (ComplexPoint X)).symm,
          (Homeomorph.Set.univ (ComplexPoint X)).symm.continuous⟩)
        (relativeCohomologyToAbsolute ℚ
          (neighborhoodSupportComplementPair (Set.univ : Set (ComplexPoint X))
            (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))) (2 * c)
          (relativeCohomologyMap ℚ (2 * c)
            (a3b4_neighborhoodPairMap Set.univ
              (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))) β))) =
      cycleComponentSheafClass X x hx := by
  have hc := normalized_prime_supported_comparison X c x hx β hβ
  have hs := prime_cycle_analytic_support X x
  clear hβ
  generalize hS : a3b4_cycleSupport X.hom
    (Function.locallyFinsuppWithin.single x (1 : ℚ)) = S at β hc ⊢
  have hS' : S = cycleComponentSupport X x := hS.symm.trans hs
  clear hS
  subst S
  rw [eq_of_heq hc]
  exact bh11_forget_support_singular X (cycleComponentAnalyticClosedSupport X x) (2 * c)
    (cycleComponentSupportedInjectiveClass X x hx)

end HodgeLean.Foundations.Motives
