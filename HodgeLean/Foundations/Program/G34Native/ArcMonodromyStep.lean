module

public import HodgeLean.Foundations.Program.G34Native.LiftedDeltaMap

@[expose] public section

/-! # Sheet transport for two arcs with common endpoints -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- The monodromy of the loop along one arc and back along another gives the exact
sheet change between their endpoints. The order of the action is retained.
Source: Hatcher, Algebraic Topology, §1.3, path lifting;
`hg5_step`, with its sphere coordinates and thirteen-puncture restriction removed. -/
theorem arc_monodromy_step {X U G : Type*} [TopologicalSpace X]
    [TopologicalSpace U] [Group G] [MulAction G U] {π : U → X}
    (hπ : IsQuotientCoveringMap π G) {a b : X} (u : π ⁻¹' {a})
    (P Q : Path a b) (g : G)
    (hm : hπ.fundamentalGroupToMulOpposite u
      (FundamentalGroup.fromPath ⟦P.trans Q.symm⟧) = MulOpposite.op g) :
    (hπ.isCoveringMap.monodromy ⟦P⟧ u : U) =
      g • (hπ.isCoveringMap.monodromy ⟦Q⟧ u : U) := by
  let T := hπ.isCoveringMap.monodromy ⟦P⟧ u
  let S := hπ.isCoveringMap.monodromy ⟦Q⟧ u
  have hk := hπ.fundamentalGroupToMulOpposite_apply_eq_iff.mp hm
  have hh : hπ.toPermFiber a g u = hπ.isCoveringMap.monodromy ⟦Q.symm⟧ T := by
    apply Subtype.ext
    change g • (u : U) =
      (hπ.isCoveringMap.monodromy
        ((Path.Homotopic.Quotient.mk P).trans (.mk Q.symm)) u : U) at hk
    rw [hπ.isCoveringMap.monodromy_trans_apply] at hk
    exact hk
  have hr := hg3_transport_retrace hπ.isCoveringMap Q u
  have hc := hπ.monodromy_toPermFiber (γ := ⟦Q.symm⟧) (e := S) (g := g)
  change (T : U) = (hπ.toPermFiber b g S : U)
  apply congrArg Subtype.val
  apply (hπ.isCoveringMap.monodromy_bijective ⟦Q.symm⟧).injective
  exact hh.symm.trans (hc.trans (congrArg (hπ.toPermFiber a g) hr)).symm

#print axioms arc_monodromy_step
end HodgeLean.Foundations.Program.G34Native
