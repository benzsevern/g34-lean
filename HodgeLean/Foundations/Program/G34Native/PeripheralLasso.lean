module

public import HodgeLean.Foundations.Program.G34Native.NielsenMarkedCoverExport

@[expose] public section

/-! # Geometric positive peripheral lassos

The chart, isolated disk, stem and circle are retained as data. The loop follows
its stem, traverses one positively oriented chart circle, and returns along the stem.
-/
set_option maxHeartbeats 400000
noncomputable section
open Topology
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- A positive peripheral lasso with an actual holomorphic coordinate disk and stem.
Source: Hatcher, Algebraic Topology, §1.3; Fried, Israel J. Math. 179 (2010),
§§1.1–1.2, peripheral markings. -/
structure PeripheralLasso (B : Set (OnePoint ℂ)) (o : ↥Bᶜ) (b : OnePoint ℂ) where
  chart : OpenPartialHomeomorph (OnePoint ℂ) ℂ
  center_mem : b ∈ chart.source
  center_zero : chart b = 0
  holomorphic : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω chart b
  radius : ℝ
  ball_target : Metric.ball (0 : ℂ) radius ⊆ chart.target
  isolated : ∀ z : ℂ, ‖z‖ < radius → z ≠ 0 → chart.symm z ∉ B
  offset : ℂ
  offset_ne : offset ≠ 0
  offset_lt : ‖offset‖ < radius
  circleBase : ↥Bᶜ
  stem : Path o circleBase
  circle : Path circleBase circleBase
  circle_eq : ∀ t, (circle t : OnePoint ℂ) = chart.symm
    (Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * offset)

/-- The actual based loop of a retained peripheral lasso.
Source: Hatcher, Algebraic Topology, §1.3. -/
def PeripheralLasso.loop {B : Set (OnePoint ℂ)} {o : ↥Bᶜ} {b : OnePoint ℂ}
    (L : PeripheralLasso B o b) : Path o o :=
  L.stem.trans (L.circle.trans L.stem.symm)

example {B : Set (OnePoint ℂ)} {o : ↥Bᶜ} {b : OnePoint ℂ}
    (L : PeripheralLasso B o b) : L.loop = L.stem.trans (L.circle.trans L.stem.symm) := rfl

/-- Lifting a geometric positive lasso detects the positive local rotation at its puncture.
Source: `RiemannRochTop_rotGen_based_circle_class`; Hatcher §1.3. -/
theorem PeripheralLasso.rotation {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) {o : D.puncturedBase} {b : OnePoint ℂ}
    (L : PeripheralLasso (Set.range D.branch) o b)
    (Γ : C(unitInterval, D.C)) (g : G)
    (hΓ : ∀ t : unitInterval, D.map (Γ t) = (L.loop.toContinuousMap.toFun t : OnePoint ℂ))
    (hend : Γ 1 = g • Γ 0) :
    ∃ q, D.map q = b ∧ b4_IsRotGen ℂ q g := by
  exact RiemannRochTop_rotGen_based_circle_class (Module.finrank_self ℂ)
    D.holomorphic_action D.map D.holomorphic_map D.galois (Set.range D.branch)
    (Set.finite_range D.branch) D.unramified_elsewhere b L.chart L.center_mem
    L.center_zero L.holomorphic L.radius L.ball_target L.isolated L.offset L.offset_lt
    L.offset_ne L.stem L.circle L.circle_eq L.loop rfl Γ g hΓ hend

#print axioms PeripheralLasso.rotation
end HodgeLean.Foundations.Program.G34Native
