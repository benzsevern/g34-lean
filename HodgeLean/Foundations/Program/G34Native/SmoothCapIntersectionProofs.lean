module

public import HodgeLean.Foundations.Program.G34Native.SmoothCapTransverseCrossing

@[expose] public section

/-! # Smooth intersection normalization of the singular cap product

The period marking retains its values on every smooth loop.
-/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations HodgeLean.Foundations.WeilHermitian
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The cap-first intersection convention is negative cocycle evaluation.
Source: Hatcher, Algebraic Topology, §3.3; Bott–Tu, Differential Forms in
Algebraic Topology, §§5–6; Griffiths–Harris, Principles of Algebraic
Geometry, §0.4 (Poincaré duality). -/
theorem smooth_cap_intersection_aux
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (P : b6m_H1 T →ₗ[ℤ] b3_periodLattice ℂ T)
    (hP : ∀ γ : b3_SmoothLoop ℂ T,
      P (b6m_loopClass T γ) = b3_latticePeriod ℂ T γ)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ T))
    (hQ : b3_IsIntersectionForm ℂ Q)
    (w : Homology ℤ (TopCat.of T) 2)
    (hw : ∀ x : T,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom w =
        b6m_surfaceLocalClass ℤ x)
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom) :
    Q (P (Simplicial.capHomologyMap ℤ 1 1 φ hφ w))
      (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z)) =
        -φ z.1 := by
  obtain ⟨γ, δ, hγ, htr, heval, hpair⟩ :=
    transverse_pairing_representatives_with_evaluation P hP Q hQ φ hφ
      (Simplicial.capHomologyMap ℤ 1 1 φ hφ w) z
  rw [hpair, smooth_cap_transverse_crossing_aux w hw φ hφ γ δ hγ htr, heval]

end HodgeLean.Foundations.Program.G34Native
