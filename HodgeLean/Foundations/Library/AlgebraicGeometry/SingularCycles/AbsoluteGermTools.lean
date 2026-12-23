module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.AbsoluteLocalComparison

@[expose] public section

/-! # Germ transport and the retained finite sum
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

lemma restricted_supported_germ (T : TopCat.{0}) (S : Set T) (n : ℕ)
    (U : Opens T) (a : T) (ha : a ∈ U)
    (v : CohomologyWithSupport ℚ T S n) :
    supportRelativeCohomologyGerm T S n U a ha
      (relativeCohomologyMap ℚ n (a3b4_neighborhoodPairMap (U : Set T) S) v) =
    supportRelativeCohomologyGerm T S n ⊤ a (by trivial)
      (relativeCohomologyMap ℚ n (a3b4_neighborhoodPairMap Set.univ S) v) := by
  exact (congrArg (supportRelativeCohomologyGerm T S n U a ha)
    (a3b4a_classLocal_restriction_comp S (Set.subset_univ (U : Set T)) n v)).symm.trans
    (supportRelativeCohomologyGerm_restrict T S n (show U ≤ ⊤ from le_top) a ha _)

lemma supportedComparison_germ (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (n : ℕ) (a : ComplexPoint X) (u : H_[S]^n(X; ℚ)) :
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X)) S n ⊤ a (by trivial)
      (relativeCohomologyMap ℚ n (a3b4_neighborhoodPairMap (M := ComplexPoint X) Set.univ (S : Set (ComplexPoint X)))
        (ccm16_supportedComparison X S n u)) = ccm5_supportGerm X S n a u := by
  rw [supportedComparison_neighborhood]
  change supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X)) S n ⊤ a (by trivial)
    (relativeCohomologyMap ℚ n (𝟙 _) _) = _
  rw [relativeCohomologyMap_id, LinearMap.id_apply]
  rfl

lemma weightedSupportedClass_germ (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (b : X.left →₀ ℚ) (k : ℕ) (hb : ∀ x ∈ b.support, Order.coheight x = k)
    (ξ : b.support) (a : ComplexPoint X)
    (hother : ∀ η ∈ (collectedCycle b).support, η ≠ ξ →
      a.underlying ∉ closure ({η} : Set X.left)) :
    ccm5_supportGerm X (absoluteClosedSupport X b) (2 * k) a (weightedSupportedClass X b k hb) =
      ccm5_supportGerm X (absoluteClosedSupport X b) (2 * k) a
        (b ξ • supportEnlarge X (component_le_absoluteClosedSupport X b ξ) (2 * k)
          (cycleComponentSupportedInjectiveClass X ξ (hb ξ ξ.2))) := by
  rw [weightedSupportedClass, map_sum]
  apply Finset.sum_eq_single ξ
  · intro η _ hη
    have hnot : a ∉ cycleComponentAnalyticClosedSupport X η :=
      hother η ((boundary_collected_support b η).mpr η.2)
        (fun he => hη (Subtype.ext he))
    rw [← map_rat_smul (supportEnlarge X (component_le_absoluteClosedSupport X b η) (2 * k))]
    exact enlargedClass_germ_zero X (component_le_absoluteClosedSupport X b η) (2 * k)
      a hnot (b η • cycleComponentSupportedInjectiveClass X η (hb η η.2))
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

end AlgebraicGeometry.SingularCycles
