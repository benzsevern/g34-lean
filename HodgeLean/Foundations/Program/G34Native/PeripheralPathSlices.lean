module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPathSquare

@[expose] public section

/-! # Path portions with exact parameter endpoints -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The affine parameter path between two points of the unit interval. -/
def peripheralIntervalSegment (s t : unitInterval) : Path s t where
  toFun u := Set.Icc.convexComb s t u
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  source' := by simp
  target' := by simp

/-- Linear interpolation between paths in the parameter interval. -/
def peripheralIntervalPathHomotopy {s t : unitInterval} (p q : Path s t) :
    p.Homotopy q where
  toFun x := Set.Icc.convexComb (p x.2) (q x.2) x.1
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  map_zero_left t := by simp
  map_one_left t := by simp
  prop' t u hu := by
    rcases hu with hu | hu
    · subst u; simp
    · have hu' : u = 1 := Set.mem_singleton_iff.mp hu
      subst u; simp

/-- The portion of a path from parameter `s` to parameter `t`. -/
def peripheralPathSlice {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) (s t : unitInterval) : Path (p s) (p t) :=
  (peripheralIntervalSegment s t).map p.continuous

/-- Adjacent portions concatenate to the direct portion, up to homotopy. -/
theorem peripheral_path_slices_trans {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) (s t u : unitInterval) :
    ((peripheralPathSlice p s t).trans (peripheralPathSlice p t u)).Homotopic
      (peripheralPathSlice p s u) := by
  have h : ((peripheralIntervalSegment s t).trans
      (peripheralIntervalSegment t u)).Homotopic (peripheralIntervalSegment s u) :=
    ⟨peripheralIntervalPathHomotopy _ _⟩
  simpa only [peripheralPathSlice, Path.map_trans] using h.map p.toContinuousMap

/-- The full portion retains the literal original path after endpoint casts. -/
theorem peripheral_path_slice_zero_one {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) :
    (peripheralPathSlice p 0 1).cast p.source.symm p.target.symm = p := by
  apply Path.ext
  funext t
  change p (Set.Icc.convexComb 0 1 t) = p t
  congr 1
  apply Subtype.ext
  simp [Set.Icc.convexComb]

end HodgeLean.Foundations.Program.G34Native
