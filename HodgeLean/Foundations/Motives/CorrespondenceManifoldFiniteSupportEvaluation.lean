module

public import HodgeLean.Foundations.Motives.CorrespondenceManifoldFiniteSupport

@[expose] public section

/-! # Actual finite supported evaluations on arbitrary manifold sources -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Original relative evaluations on a manifold source split as the finite
sum of the actual images of isolated point representatives.
Source: Hatcher, Algebraic Topology, Lemma 3.27 and naturality of evaluation. -/
theorem manifold_finite_support_map_evaluation
    {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (n : ℕ) (hn : Module.finrank ℝ E = n) (S : Finset M)
    (P : TopPair) (F : TopPair.ofSubset (X := TopCat.of M) (S : Set M)ᶜ ⟶ P)
    (μ : (x : S) → RelativeHomology ℚ (pointComplementPair x.1) n)
    (z : S → RelativeHomology ℚ (TopPair.ofSubset (X := TopCat.of M) (S : Set M)ᶜ) n)
    (hz : ∀ x : S, relativeHomologyMap ℚ n
      (supportInclusionPairMap (TopCat.of M) (Set.singleton_subset_iff.mpr x.2)) (z x) = μ x)
    (hzother : ∀ x y : S, y ≠ x → relativeHomologyMap ℚ n
      (supportInclusionPairMap (TopCat.of M) (Set.singleton_subset_iff.mpr y.2)) (z x) = 0)
    (ν : S → RelativeHomology ℚ P n)
    (hF : ∀ x, relativeHomologyMap ℚ n F (z x) = ν x)
    (w : S → ℚ)
    (v : RelativeHomology ℚ (TopPair.ofSubset (X := TopCat.of M) (S : Set M)ᶜ) n)
    (hv : ∀ x : S, relativeHomologyMap ℚ n
      (supportInclusionPairMap (TopCat.of M) (Set.singleton_subset_iff.mpr x.2)) v = w x • μ x)
    (β : RelativeCohomology ℚ P n) :
    relativeCohomologyEquivDualHomology ℚ P n β (relativeHomologyMap ℚ n F v) =
      ∑ x : S, w x * relativeCohomologyEquivDualHomology ℚ P n β (ν x) := by
  classical
  have hsum : v = ∑ x : S, w x • z x := by
    apply (manifold_finite_support_restrictions_bijective (E := E) n hn S).1
    funext y
    dsimp only
    rw [map_sum, Finset.sum_eq_single y]
    · rw [map_smul, hz y, hv y]
    · intro x _ hxy
      rw [map_smul, hzother x y hxy.symm, smul_zero]
    · simp
  rw [hsum, map_sum, map_sum]
  simp only [map_smul, hF, smul_eq_mul]

end HodgeLean.Foundations.Motives
