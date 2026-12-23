module

public import HodgeLean.Foundations.Program.G34Native.BranchedCellLift
public import HodgeLean.Foundations.Program.G34Native.LiftedDeltaMap

@[expose] public section

/-! # Uniqueness on an edge with one possible ramified endpoint -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- Lifts of an edge unramified before its terminal endpoint agree if they start together.
The terminal endpoint may be a branch point.
Source: Hatcher, Algebraic Topology, §1.3; `GaloisCurveCover.lift_unique_dense`. -/
theorem GaloisCurveCover.edge_unique_start {G : Type} [Group G] [Finite G]
    {r : ℕ} (D : GaloisCurveCover G r)
    (σ τ : C(unitInterval, D.C)) (hp : ∀ t, D.map (σ t) = D.map (τ t))
    (hu : ∀ t : unitInterval, t ≠ 1 → D.map (σ t) ∉ Set.range D.branch)
    (h0 : σ 0 = τ 0) : σ = τ := by
  exact D.lift_unique_dense {t | t < 1} isPreconnected_Iio hg5_Iio_dense σ τ hp
    (fun t ht => hu t (ne_of_lt ht)) 0 (by simp) h0

/-- Lifts of an edge unramified after its initial endpoint agree if they end together.
The initial endpoint may be a branch point.
Source: Hatcher, Algebraic Topology, §1.3; `GaloisCurveCover.lift_unique_dense`. -/
theorem GaloisCurveCover.edge_unique_end {G : Type} [Group G] [Finite G]
    {r : ℕ} (D : GaloisCurveCover G r)
    (σ τ : C(unitInterval, D.C)) (hp : ∀ t, D.map (σ t) = D.map (τ t))
    (hu : ∀ t : unitInterval, t ≠ 0 → D.map (σ t) ∉ Set.range D.branch)
    (h1 : σ 1 = τ 1) : σ = τ := by
  exact D.lift_unique_dense {t | 0 < t} isPreconnected_Ioi hg5_Ioi_dense σ τ hp
    (fun t ht => hu t (ne_of_gt ht)) 1 (by simp) h1

#print axioms GaloisCurveCover.edge_unique_end

#print axioms GaloisCurveCover.edge_unique_start
end HodgeLean.Foundations.Program.G34Native
