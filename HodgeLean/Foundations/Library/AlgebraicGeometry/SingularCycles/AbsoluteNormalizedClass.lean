module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.AbsoluteBoundaryDetection

@[expose] public section

/-! # Identification with the retained weighted component class
-/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.ComplexPoint
open TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open scoped Classical
namespace AlgebraicGeometry.SingularCycles

attribute [local irreducible] ccm4_supportHModule ccm16_supportedComparison weightedSupportedClass

set_option maxRecDepth 2048 in
lemma normalized_eq_weightedSupportedClass
    (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (b : X.left →₀ ℚ) (k : ℕ) (hb : ∀ x ∈ b.support, Order.coheight x = k)
    (c : CohomologyWithSupport ℚ (TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom (collectedCycle b)) (2 * k))
    (hc : a3b4_IsCycleClass X.hom (collectedCycle b) k c) :
    c = ccm16_supportedComparison X (absoluteClosedSupport X b) (2 * k)
      (weightedSupportedClass X b k hb) := by
  let S := absoluteClosedSupport X b
  let B := a3b4a_classRegularBoundary X.hom (collectedCycle b) k
  have hcod : ∀ x ∈ (collectedCycle b).support, (k : ℕ∞) ≤ Order.coheight x := by
    intro x hx
    exact (hb x ((boundary_collected_support b x).mp hx)).ge
  have hB : ∀ x ∈ B, ((k + 1 : ℕ) : ℕ∞) ≤ Order.coheight x :=
    a3b4a_classRegularBoundary_coheight X.hom (collectedCycle b) k hcod
  let β := ccm16_supportedComparison X S (2 * k) (weightedSupportedClass X b k hb)
  change c = β
  apply boundary_eq_of_supported_germs X.hom (collectedCycle b) k hcod B
    (a3b4a_classRegularBoundary_le X.hom (collectedCycle b) k) hB
  intro a haB
  by_cases haS : a ∈ S
  · obtain ⟨ξ, hξ, _, haξ, hreg, hother⟩ :=
      a3b4a_classRegularBoundary_unique_component X.hom (collectedCycle b) k hcod
        a.underlying haS haB
    let ξ' : b.support := ⟨ξ, (boundary_collected_support b ξ).mp hξ⟩
    have hareg : a ∈ cycleComponentSmoothSupportAmbientOpen X ξ := hreg
    have hg := normalized_component_germ X b k hb c hc ξ' a haξ hareg hother
    have hsum := weightedSupportedClass_germ X b k hb ξ' a hother
    have hβ := supportedComparison_germ X S (2 * k) a (weightedSupportedClass X b k hb)
    exact hg.trans (hsum.symm.trans hβ.symm)
  · have hz (v : RelativeCohomology ℚ (neighborhoodSupportComplementPair (Set.univ : Set (ComplexPoint X)) (S : Set (ComplexPoint X))) (2 * k)) :
        supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X)) S (2 * k) ⊤ a (by trivial) v = 0 :=
      supportRelativeCohomologyGerm_eq_zero_of_not_mem (TopCat.of (ComplexPoint X)) S (2 * k)
        S.isClosed ⊤ a (by trivial) haS v
    exact (hz _).trans (hz _).symm

end AlgebraicGeometry.SingularCycles
