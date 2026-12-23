module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cChartHomology

@[expose] public section

/-! # Local detection of relative surface classes with compact support -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- Two surface classes supported on the same compact set agree if all their
point-supported images agree. This applies to relative annular representatives.
Source: Hatcher, Algebraic Topology, §3.3, Theorem 3.26. -/
theorem surface_supported_two_class_eq_of_local_eq
    {T : Type} [TopologicalSpace T] [T2Space T] [ChartedSpace ℂ T]
    {A : Set T} (hA : IsCompact A)
    (u v : RelativeHomology ℤ (TopPair.ofSubset (X := TopCat.of T) Aᶜ) 2)
    (h : ∀ (x : T) (hx : x ∈ A),
      relativeHomologyMap ℤ 2
          (supportInclusionPairMap (TopCat.of T) (Set.singleton_subset_iff.mpr hx)) u =
        relativeHomologyMap ℤ 2
          (supportInclusionPairMap (TopCat.of T) (Set.singleton_subset_iff.mpr hx)) v) :
    u = v := by
  apply sub_eq_zero.mp
  apply (b6m_compact_manifold_local_homology ℤ (E := ℂ)
    Complex.finrank_real_complex hA).2
  intro x hx
  rw [map_sub, h x hx, sub_self]

end HodgeLean.Foundations.Program.G34Native
