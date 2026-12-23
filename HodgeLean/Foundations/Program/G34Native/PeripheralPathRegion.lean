module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPathSlices

@[expose] public section

/-! # Retaining pointwise regions under path operations -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A pointwise region containing both path portions contains their concatenation. -/
theorem peripheral_path_region_trans {X : Type} [TopologicalSpace X]
    {x y z : X} (P : X → Prop) (p : Path x y) (q : Path y z)
    (hp : ∀ t, P (p t)) (hq : ∀ t, P (q t)) :
    ∀ t, P ((p.trans q) t) := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

end HodgeLean.Foundations.Program.G34Native
