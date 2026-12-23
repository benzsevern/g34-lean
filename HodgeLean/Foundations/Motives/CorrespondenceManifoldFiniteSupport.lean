module

public import HodgeLean.Adapters.NormalConeB4aGysinFiniteSupport

@[expose] public section

/-! # Finite supported top classes in arbitrary original manifold coordinates -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Point restrictions determine and realize every top-dimensional relative
class on a finite support in an arbitrary Hausdorff charted manifold.
Source: Hatcher, Algebraic Topology, Lemma 3.27. -/
theorem manifold_finite_support_restrictions_bijective
    {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (n : ℕ) (hn : Module.finrank ℝ E = n) (S : Finset M) :
    Function.Bijective (fun z : RelativeHomology ℚ
      (TopPair.ofSubset (X := TopCat.of M) (S : Set M)ᶜ) n =>
        fun x : S => relativeHomologyMap ℚ n
          (supportInclusionPairMap (TopCat.of M) (Set.singleton_subset_iff.mpr x.2)) z) := by
  refine ⟨?_, a3b4a_gysin_finite_support_restrictions_surjective S n⟩
  intro a b hab
  apply sub_eq_zero.mp
  apply (j5c_compact_manifold (M := M) (E := E) hn S.finite_toSet.isCompact).2
  intro x hx
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun hab ⟨x, hx⟩)

end HodgeLean.Foundations.Motives
