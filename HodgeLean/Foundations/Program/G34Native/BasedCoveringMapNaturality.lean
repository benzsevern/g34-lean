module

public import HodgeLean.Foundations.Program.G34Native.PuncturedGeometricCover

@[expose] public section

/-! # Based monodromy under equivariant maps of covering spaces -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- An equivariant map over a common base preserves the based monodromy homomorphism.
Source: Hatcher, Algebraic Topology, §1.3, uniqueness of path lifting. -/
theorem based_monodromy_naturality {G X U V : Type} [Group G]
    [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace V]
    [MulAction G U] [MulAction G V]
    (p : U → X) (q : V → X)
    (hp : IsQuotientCoveringMap p G) (hq : IsQuotientCoveringMap q G)
    (F : C(U, V)) (hF : ∀ u, q (F u) = p u)
    (hFG : ∀ (g : G) (u : U), F (g • u) = g • F u)
    (y : X) (e : p ⁻¹' {y}) :
    hq.fundamentalGroupToMulOpposite
      ⟨F e, (hF e).trans e.2⟩ = hp.fundamentalGroupToMulOpposite e := by
  ext γ
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective γ.toPath
  have hc' : FundamentalGroup.fromPath ⟦c⟧ = γ := congrArg FundamentalGroup.fromPath hc
  let L := hp.isCoveringMap.liftPath c.toContinuousMap e.1 (c.source.trans e.2.symm)
  have hL : L 1 = (hp.fundamentalGroupToMulOpposite e γ).unop • e.1 := by
    have h1 := hp.isCoveringMap.monodromy_eq_apply_one (γ := c) (e := e) (Γ := L)
      (hp.isCoveringMap.liftPath_lifts _ _ _) (hp.isCoveringMap.liftPath_zero _ _ _)
    have h2 := hp.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := γ)
    rw [← h1, h2, show γ.asHom = Path.Homotopic.Quotient.mk c from hc.symm]
  rw [← hc']
  change _ = MulOpposite.op _
  apply hq.fundamentalGroupToMulOpposite_apply_mk_eq (Γ := F.comp L)
  · funext t
    exact (hF (L t)).trans (congrFun (hp.isCoveringMap.liftPath_lifts _ _ _) t)
  · exact congrArg F (hp.isCoveringMap.liftPath_zero _ _ _)
  · change F (L 1) = _
    rw [hL, hFG]
    rw [hc']
    rfl

#print axioms based_monodromy_naturality
end HodgeLean.Foundations.Program.G34Native
