module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPathSquare

@[expose] public section

/-! # Crossing-path relations from a square with one fixed endpoint -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A square with fixed starting endpoint identifies its final path with the
initial path followed by the retained endpoint loop, in that order.
Source: Hatcher, Algebraic Topology, §1.1, path homotopies. -/
theorem peripheral_fixed_start_square {X : Type} [TopologicalSpace X] {x y : X}
    (F : C(unitInterval × unitInterval, X)) (p q : Path x y) (c : Path y y)
    (hp : ∀ u, F (0, u) = p u) (hq : ∀ u, F (1, u) = q u)
    (hx : ∀ t, F (t, 0) = x) (hc : ∀ t, F (t, 1) = c t) :
    (p.trans c).Homotopic q := by
  have h00 : F (0, 0) = x := hx 0
  have h01 : F (0, 1) = y := (hp 1).trans p.target
  have h10 : F (1, 0) = x := hx 1
  have h11 : F (1, 1) = y := (hq 1).trans q.target
  have ep : ((peripheralSquareVertical 0).map F.continuous).cast h00.symm h01.symm = p := by
    apply Path.ext; funext u; exact hp u
  have eq : ((peripheralSquareVertical 1).map F.continuous).cast h10.symm h11.symm = q := by
    apply Path.ext; funext u; exact hq u
  have ex : ((peripheralSquareHorizontal 0).map F.continuous).cast h00.symm h10.symm =
      Path.refl x := by
    apply Path.ext; funext t; exact hx t
  have ec : ((peripheralSquareHorizontal 1).map F.continuous).cast h01.symm h11.symm = c := by
    apply Path.ext; funext t; exact hc t
  have h := (peripheral_path_square_boundary F).pathCast h00.symm h11.symm
  rw [Path.cast_trans _ _ h00.symm h01.symm h11.symm,
    Path.cast_trans _ _ h00.symm h10.symm h11.symm, ep, eq, ex, ec] at h
  exact h.trans (Path.Homotopic.refl_trans q)

end HodgeLean.Foundations.Program.G34Native
