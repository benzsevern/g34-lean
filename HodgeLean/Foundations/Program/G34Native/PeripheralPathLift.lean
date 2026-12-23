module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLasso

@[expose] public section

/-! # Normalized lifts of the retained peripheral paths -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- Lift the specified geometric lasso, retaining its literal path and exact endpoint.
Source: Hatcher, Algebraic Topology, §1.3, path and homotopy lifting. -/
theorem GaloisCurveCover.lift_peripheral_lasso {G : Type} [Group G] [Finite G]
    {r : ℕ} (D : GaloisCurveCover G r) (y : D.puncturedBase)
    (x : D.puncturedMap ⁻¹' {y}) {b : OnePoint ℂ}
    (L : PeripheralLasso (Set.range D.branch) y b) (g : G)
    (hm : D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x
      (FundamentalGroup.fromPath ⟦L.loop⟧) = MulOpposite.op g) :
    ∃ Λ : C(unitInterval, D.puncturedSurface),
      (∀ t, D.puncturedMap (Λ t) = L.loop.toContinuousMap.toFun t) ∧
      Λ 0 = x.1 ∧ Λ 1 = g • x.1 := by
  let c : Path y y := L.loop
  let hq := D.puncturedMap_isQuotientCoveringMap
  let hc := hq.isCoveringMap
  let Λ := hc.liftPath c.toContinuousMap x.1 (c.source.trans x.2.symm)
  refine ⟨Λ, ?_, hc.liftPath_zero _ _ _, ?_⟩
  · intro t
    exact congrFun (hc.liftPath_lifts _ _ _) t
  · have h1 := hc.monodromy_eq_apply_one (γ := c) (e := x) (Γ := Λ)
      (hc.liftPath_lifts _ _ _) (hc.liftPath_zero _ _ _)
    have h2 := hq.unop_fundamentalGroupToMulOpposite_smul
      (e := x) (γ := FundamentalGroup.fromPath ⟦c⟧)
    rw [hm, MulOpposite.unop_op] at h2
    change Λ 1 = _
    rw [← h1, h2]
    rfl

#print axioms GaloisCurveCover.lift_peripheral_lasso
end HodgeLean.Foundations.Program.G34Native
