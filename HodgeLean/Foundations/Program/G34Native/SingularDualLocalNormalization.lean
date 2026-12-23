module

public import HodgeLean.Foundations.Program.G34Native.SingularDualRepresentative
public import HodgeLean.Foundations.Program.G34Native.SmoothCapLocalOrientation

@[expose] public section

/-! # Replacing a fundamental cycle using its local normalization -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ChartedSpace ℂ T]

/-- Equality at every point of a compact surface determines the absolute
two-dimensional homology class.
Source: Hatcher, Algebraic Topology, Theorem 3.26, local detection of top homology. -/
theorem surface_two_class_eq_of_local_eq
    (u v : Homology ℤ (TopCat.of T) 2)
    (h : ∀ x : T,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom u =
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom v) :
    u = v := by
  apply sub_eq_zero.mp
  apply b6m_absolute_topHomology_point_detection ℤ (E := ℂ) Complex.finrank_real_complex
  intro x
  rw [map_sub, h x, sub_self]

/-- A geometric two-cycle with the same pointwise normalization may replace
the original two-cycle in the dual-spoke representative.
Source: Hatcher, Algebraic Topology, §3.3 and Theorem 3.26. -/
theorem singularDualCycle_class_eq_of_local_eq
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (c d : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 2).g.hom)
    (h : ∀ x : T,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
          (((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass c) =
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
          (((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass d)) :
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (singularDualCycle φ hφ c) =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (singularDualCycle φ hφ d) :=
  singularDualCycle_class_eq_of_homology_eq φ hφ c d
    (surface_two_class_eq_of_local_eq _ _ h)

open scoped Manifold ContDiff in
/-- On a connected compact complex curve, equality at one point determines
an absolute two-class.
Source: Hatcher, Algebraic Topology, Theorem 3.26, the orientation generator. -/
theorem surface_two_class_eq_of_one_local_eq
    [ConnectedSpace T] [IsManifold 𝓘(ℂ, ℂ) 1 T]
    (u v : Homology ℤ (TopCat.of T) 2) (x : T)
    (h : (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom u =
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom v) :
    u = v := by
  have hx : (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom (u - v) =
      (0 : ℤ) • b6m_surfaceLocalClass ℤ x := by
    rw [map_sub, h, sub_self, zero_smul]
  have hall := hga_surface_class_of_one_local_value (u - v) 0 x hx
  apply surface_two_class_eq_of_local_eq
  intro y
  have hy := hall y
  rw [map_sub, zero_smul] at hy
  exact sub_eq_zero.mp hy

end HodgeLean.Foundations.Program.G34Native
