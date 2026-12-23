module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLassoLocalTransport

@[expose] public section

/-! # Images of positive lassos under local holomorphic coordinate changes -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- A sphere homeomorphism whose inverse is holomorphic at the image puncture preserves
its positive lasso, with the exact mapped loop and actual image base point. -/
theorem peripheral_lasso_image_at {B B' : Set (OnePoint ℂ)}
    (e : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (eB : ↥Bᶜ ≃ₜ ↥B'ᶜ) (heB : ∀ z, (eB z : OnePoint ℂ) = e z)
    {o : ↥Bᶜ} {b : OnePoint ℂ}
    (he : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (e b))
    (L : PeripheralLasso B o b) :
    ∃ M : PeripheralLasso B' (eB o) (e b),
      M.loop = L.loop.map eB.continuous := by
  have havoid : ∀ z : ℂ, ‖z‖ < L.radius → z ≠ 0 → e (L.chart.symm z) ∉ B' := by
    intro z hz hz0
    let q : ↥Bᶜ := ⟨L.chart.symm z, L.isolated z hz hz0⟩
    have hq := (eB q).2
    rw [Set.mem_compl_iff, heB] at hq
    exact hq
  let M : PeripheralLasso B' (eB o) (e b) := {
    chart := e.symm.toOpenPartialHomeomorph.trans L.chart
    center_mem := ⟨Set.mem_univ _, by
      change e.symm (e b) ∈ L.chart.source
      rw [e.symm_apply_apply]
      exact L.center_mem⟩
    center_zero := by
      change L.chart (e.symm (e b)) = 0
      rw [e.symm_apply_apply]
      exact L.center_zero
    holomorphic := (show ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω L.chart
      (e.symm (e b)) by simpa only [e.symm_apply_apply] using L.holomorphic).comp (e b) he
    radius := L.radius
    ball_target := fun z hz => ⟨L.ball_target hz, Set.mem_univ _⟩
    isolated := havoid
    offset := L.offset
    offset_ne := L.offset_ne
    offset_lt := L.offset_lt
    circleBase := eB L.circleBase
    stem := L.stem.map eB.continuous
    circle := L.circle.map eB.continuous
    circle_eq := fun t => by
      change (eB (L.circle t) : OnePoint ℂ) = e (L.chart.symm _)
      rw [heB, L.circle_eq] }
  refine ⟨M, ?_⟩
  change (L.stem.map eB.continuous).trans
    ((L.circle.map eB.continuous).trans (L.stem.map eB.continuous).symm) = _
  rw [PeripheralLasso.loop, Path.map_trans, Path.map_trans, Path.map_symm]

#print axioms peripheral_lasso_image_at
end HodgeLean.Foundations.Program.G34Native
