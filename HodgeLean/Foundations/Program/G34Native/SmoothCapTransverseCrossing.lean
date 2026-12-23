module

public import HodgeLean.Foundations.Program.G34Native.SingularDualCrossing

@[expose] public section

/-! # Smooth transverse crossings of a singular cap class -/

set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- A smooth representative of a cap class counts transverse crossings against
another smooth loop by negative cocycle evaluation on that loop.
Source: Hatcher, Algebraic Topology, §3.3; Bott–Tu, Differential Forms in
Algebraic Topology, §§5–6; Griffiths–Harris, Principles of Algebraic
Geometry, §0.4. -/
theorem smooth_cap_transverse_crossing_aux
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (w : Homology ℤ (TopCat.of T) 2)
    (hw : ∀ x : T,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom w =
        b6m_surfaceLocalClass ℤ x)
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (γ δ : b3_SmoothLoop ℂ T)
    (hγ : b6m_loopClass T γ = Simplicial.capHomologyMap ℤ 1 1 φ hφ w)
    (htr : b3_Transverse ℂ γ δ) :
    b3_intersection ℂ γ δ = -φ (smoothLoopSingularCycle δ).1 := by
  obtain ⟨c, hc, hdual⟩ := singular_cap_dual_representative φ hφ w
  apply singular_dual_transverse_crossing_aux c (fun x ↦ ?_) φ hφ γ δ
    (hγ.trans hdual) htr
  rw [hc]
  exact hw x

end HodgeLean.Foundations.Program.G34Native
