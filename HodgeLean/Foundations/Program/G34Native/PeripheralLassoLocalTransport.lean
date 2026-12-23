module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLassoTransport

@[expose] public section

/-! # Transport through a coordinate change holomorphic at one puncture -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Pull a positive peripheral circle back through a sphere map holomorphic at its puncture.
The punctured-space homeomorphism must be the restriction of the same sphere map.
Source: Hatcher §1.3; composition of holomorphic coordinate germs at the named puncture. -/
theorem peripheral_lasso_pullback_at {B B' : Set (OnePoint ℂ)}
    (e : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (eB : ↥Bᶜ ≃ₜ ↥B'ᶜ) (heB : ∀ z, (eB z : OnePoint ℂ) = e z)
    {o : ↥Bᶜ} {b : OnePoint ℂ}
    (he : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e b) (L : PeripheralLasso B' (eB o) (e b)) :
    ∃ M : PeripheralLasso B o b,
      M.loop.map eB.continuous = L.loop := by
  have hinv : ∀ z : ↥B'ᶜ, (eB.symm z : OnePoint ℂ) = e.symm z := by
    intro z
    apply e.injective
    rw [← heB, eB.apply_symm_apply, e.apply_symm_apply]
  have havoid : ∀ z : ℂ, ‖z‖ < L.radius → z ≠ 0 → e.symm (L.chart.symm z) ∉ B := by
    intro z hz hz0 hmem
    have hnot := L.isolated z hz hz0
    have hcomp : e (e.symm (L.chart.symm z)) ∉ B' := by
      rw [e.apply_symm_apply]
      exact hnot
    let q : ↥B'ᶜ := ⟨e (e.symm (L.chart.symm z)), hcomp⟩
    have hq := (eB.symm q).2
    rw [hinv] at hq
    have hq' : e.symm (L.chart.symm z) ∉ B := by
      simpa only [q, e.symm_apply_apply, Set.mem_compl_iff] using hq
    exact hq' hmem
  let M : PeripheralLasso B o b := {
    chart := e.toOpenPartialHomeomorph.trans L.chart
    center_mem := ⟨Set.mem_univ _, L.center_mem⟩
    center_zero := L.center_zero
    holomorphic := L.holomorphic.comp b he
    radius := L.radius
    ball_target := fun z hz => ⟨L.ball_target hz, Set.mem_univ _⟩
    isolated := havoid
    offset := L.offset
    offset_ne := L.offset_ne
    offset_lt := L.offset_lt
    circleBase := eB.symm L.circleBase
    stem := (L.stem.map eB.symm.continuous).cast (eB.symm_apply_apply o).symm rfl
    circle := L.circle.map eB.symm.continuous
    circle_eq := fun t => by
      change (eB.symm (L.circle t) : OnePoint ℂ) = e.symm (L.chart.symm _)
      rw [hinv, L.circle_eq] }
  refine ⟨M, ?_⟩
  apply Path.ext
  funext t
  apply eB.symm.injective
  change eB.symm (eB (M.loop.toContinuousMap.toFun t)) =
    eB.symm (L.loop.toContinuousMap.toFun t)
  rw [eB.symm_apply_apply]
  dsimp only [M, PeripheralLasso.loop, Path.trans, Path.symm, Path.map, Path.map', Path.cast,
    Path.extend, Set.IccExtend, Function.comp_apply]
  simp only [Path.coe_mk_mk, ContinuousMap.coe_mk, Function.comp_apply]
  split_ifs <;> rfl

#print axioms peripheral_lasso_pullback_at
end HodgeLean.Foundations.Program.G34Native
