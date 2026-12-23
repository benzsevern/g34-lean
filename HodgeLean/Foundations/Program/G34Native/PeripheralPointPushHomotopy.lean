module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedHomeomorph
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section

/-! # The exact inner action of a moving base point -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The trace of a homotopy from the identity gives left conjugation, with
multiplication in the fundamental group taken in its categorical order.
Source: Hatcher, Algebraic Topology, Proposition 1.5. -/
theorem peripheral_homotopy_inner_action {X : Type} [TopologicalSpace X]
    (f : C(X, X)) (H : ContinuousMap.Homotopy (ContinuousMap.id X) f)
    (y : X) (hy : f y = y) :
    let a : Path y y := (H.evalAt y).cast rfl hy.symm
    ∀ x : FundamentalGroup X y,
      FundamentalGroup.mapOfEq f hy x =
        FundamentalGroup.fromPath ⟦a⟧ * x * (FundamentalGroup.fromPath ⟦a⟧)⁻¹ := by
  dsimp only
  intro x
  obtain ⟨p, hp⟩ := Quotient.exists_rep x.toPath
  have hx : FundamentalGroup.fromPath ⟦p⟧ = x := congrArg FundamentalGroup.fromPath hp
  rw [← hx, FundamentalGroup.mapOfEq_apply]
  let a : Path y y := (H.evalAt y).cast rfl hy.symm
  let q : Path y y := (p.map f.continuous).cast hy.symm hy.symm
  have hs : (p.trans a).Homotopic (a.trans q) := by
    obtain ⟨K⟩ := Path.Homotopic.map_trans_evalAt H p
    have h : (((p.map (ContinuousMap.id X).continuous).trans (H.evalAt y)).cast rfl hy.symm).Homotopic
        (((H.evalAt y).trans (p.map f.continuous)).cast rfl hy.symm) :=
      ⟨K.pathCast rfl hy.symm⟩
    have hleft : ((p.map (ContinuousMap.id X).continuous).trans (H.evalAt y)).cast
        rfl hy.symm = p.trans a := by ext t; rfl
    have hright : ((H.evalAt y).trans (p.map f.continuous)).cast rfl hy.symm =
        a.trans q := by ext t; rfl
    rwa [hleft, hright] at h
  have he : FundamentalGroup.fromPath ⟦a⟧ * FundamentalGroup.fromPath ⟦p⟧ =
      FundamentalGroup.fromPath ⟦q⟧ * FundamentalGroup.fromPath ⟦a⟧ := by
    exact congrArg FundamentalGroup.fromPath (Quotient.sound hs)
  change FundamentalGroup.fromPath ⟦q⟧ = _
  calc
    _ = (FundamentalGroup.fromPath ⟦q⟧ * FundamentalGroup.fromPath ⟦a⟧) *
        (FundamentalGroup.fromPath ⟦a⟧)⁻¹ := by rw [mul_inv_cancel_right]
    _ = _ := by rw [← he]

#print axioms peripheral_homotopy_inner_action
end HodgeLean.Foundations.Program.G34Native
