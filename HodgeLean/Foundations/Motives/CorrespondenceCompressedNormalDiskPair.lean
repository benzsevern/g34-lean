module

public import HodgeLean.Foundations.Motives.CorrespondenceAmbientNormalDiskPair
public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ChartNeighborhoodOrientation

@[expose] public section

/-! # Original normal disks with global radial coordinate parametrizations -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original ambient normal-disk pair map preceded by its actual global
radial coordinate parametrization.
Source: Bott--Tu, Differential Forms in Algebraic Topology, §6. -/
def compressedNormalDiskPair {M : Type} [TopologicalSpace M] (r c : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (x : M)
    (V : Set (Fin c → ℂ)) (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball (0 : Fin c → ℂ) ρ ⊆ V) :
    puncturedPair ℂ c ⟶ TopPair.ofSubset (X := TopCat.of M) Sᶜ :=
  radialTargetPointPairMap c V 0 ρ hρ hball 0 0 (OpenPartialHomeomorph.univBall_apply_zero _ _) ≫
    ambientNormalDiskPair r c e S hS x V hV

end HodgeLean.Foundations.Motives
