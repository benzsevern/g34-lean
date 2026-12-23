module

public import HodgeLean.Foundations.Motives.CorrespondenceCompressedNormalDiskPair

@[expose] public section

/-! # Actual continuous maps underlying original globally parametrized normal disks -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual ambient continuous map underlying the original compressed
normal-disk pair map.
Source: Bott--Tu, Differential Forms in Algebraic Topology, §6. -/
def compressedNormalDiskMap {M : Type} [TopologicalSpace M] (r c : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (x : M)
    (V : Set (Fin c → ℂ)) (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball (0 : Fin c → ℂ) ρ ⊆ V) : C(Fin c → ℂ, M) :=
  (compressedNormalDiskPair r c e S hS x V hV ρ hρ hball).hom.right.hom

/-- The original compressed normal-disk map retains its literal inverse
chart and radial-coordinate function at every parameter. -/
theorem compressedNormalDiskMap_apply {M : Type} [TopologicalSpace M] (r c : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (x : M)
    (V : Set (Fin c → ℂ)) (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball (0 : Fin c → ℂ) ρ ⊆ V) (v : Fin c → ℂ) :
    compressedNormalDiskMap r c e S hS x V hV ρ hρ hball v =
      e.symm ((e x).1, OpenPartialHomeomorph.univBall (0 : Fin c → ℂ) ρ (v + 0)) := rfl

end HodgeLean.Foundations.Motives
