module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLoopConjugacy
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-! # Retained boundary paths of a continuous square -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Interpolate two paths in the parameter square while retaining both endpoints. -/
def peripheralSquarePathHomotopy {a b : unitInterval × unitInterval} (p q : Path a b) :
    p.Homotopy q where
  toFun x := (Set.Icc.convexComb (p x.2).1 (q x.2).1 x.1,
    Set.Icc.convexComb (p x.2).2 (q x.2).2 x.1)
  continuous_toFun := by
    apply Continuous.prodMk
    all_goals apply Continuous.subtype_mk; fun_prop
  map_zero_left t := by simp
  map_one_left t := by simp
  prop' t u hu := by
    rcases hu with hu | hu
    · subst u; simp
    · have hu' : u = 1 := Set.mem_singleton_iff.mp hu
      subst u; simp

/-- The vertical parameter edge at fixed first coordinate. -/
def peripheralSquareVertical (t : unitInterval) : Path (t, (0 : unitInterval)) (t, (1 : unitInterval)) where
  toFun u := (t, u)
  continuous_toFun := continuous_const.prodMk continuous_id
  source' := rfl
  target' := rfl

/-- The horizontal parameter edge at fixed second coordinate. -/
def peripheralSquareHorizontal (u : unitInterval) : Path ((0 : unitInterval), u) ((1 : unitInterval), u) where
  toFun t := (t, u)
  continuous_toFun := continuous_id.prodMk continuous_const
  source' := rfl
  target' := rfl

/-- The two oriented boundary routes of a continuous square retain the same path class.
Source: Hatcher, Algebraic Topology, §1.1, homotopies and path composition. -/
theorem peripheral_path_square_boundary {X : Type} [TopologicalSpace X]
    (F : C(unitInterval × unitInterval, X)) :
    (((peripheralSquareVertical 0).map F.continuous).trans
      ((peripheralSquareHorizontal 1).map F.continuous)).Homotopic
    (((peripheralSquareHorizontal 0).map F.continuous).trans
      ((peripheralSquareVertical 1).map F.continuous)) := by
  have h : ((peripheralSquareVertical 0).trans (peripheralSquareHorizontal 1)).Homotopic
      ((peripheralSquareHorizontal 0).trans (peripheralSquareVertical 1)) :=
    ⟨peripheralSquarePathHomotopy _ _⟩
  simpa only [Path.map_trans] using h.map F

end HodgeLean.Foundations.Program.G34Native
