module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelSegments

@[expose] public section

/-! # Explicit exterior model stems down to positive-height endpoints -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Pointwise equality on two path portions persists under concatenation. -/
theorem peripheral_path_trans_pointwise {X Y : Type} [TopologicalSpace X]
    {x y z : X} (f g : X → Y) (p : Path x y) (q : Path y z)
    (hp : ∀ t, f (p t) = g (p t)) (hq : ∀ t, f (q t) = g (q t))
    (t : unitInterval) : f ((p.trans q) t) = g ((p.trans q) t) := by
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- The endpoint immediately above a finite puncture, with any positive height. -/
def peripheralStandardModelStemPoint (n : ℕ) (j : Fin (n + 1)) (ε : ℝ) (hε : 0 < ε) :
    {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)} :=
  ⟨((peripheralStandardMark n j : ℂ) + ε * Complex.I : ℂ),
    peripheral_standard_upper_avoids n _ (by simpa using hε)⟩

/-- Across at the common exterior height, then down over the selected mark. -/
def peripheralStandardExteriorModelStem (n : ℕ) (j : Fin (n + 1))
    (ε : ℝ) (hε : 0 < ε) :
    Path (peripheralStandardExteriorBase n) (peripheralStandardModelStemPoint n j ε hε) := by
  let x : ℂ := mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let y : ℂ := (peripheralStandardMark n j : ℂ) +
    (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let z : ℂ := (peripheralStandardMark n j : ℂ) + ε * Complex.I
  have hx : 0 < x.im := by simp [x, mr_centre]; positivity
  have hy : 0 < y.im := by simp [y]; positivity
  have hz : 0 < z.im := by simpa [z] using hε
  exact (peripheralStandardModelSegment n x y
    (peripheral_standard_model_segment_upper n x y hx hy)).trans
      (peripheralStandardModelSegment n y z
        (peripheral_standard_model_segment_upper n y z hy hz))

/-- Every point of this stem is fixed when its label is exterior to the block. -/
theorem peripheral_standard_exterior_model_stem_fixed (n : ℕ) (a b j : Fin (n + 1))
    (hj : j < a ∨ b < j) (ε : ℝ) (hε : 0 < ε) (t : unitInterval) :
    (peripheralStandardIntervalTwist n a b).sphere
      (peripheralStandardExteriorModelStem n j ε hε t : OnePoint ℂ) =
      peripheralStandardExteriorModelStem n j ε hε t := by
  let x : ℂ := mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let y : ℂ := (peripheralStandardMark n j : ℂ) +
    (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let z : ℂ := (peripheralStandardMark n j : ℂ) + ε * Complex.I
  have hx : 0 < x.im := by simp [x, mr_centre]; positivity
  have hy : 0 < y.im := by simp [y]; positivity
  have hz : 0 < z.im := by simpa [z] using hε
  exact peripheral_path_trans_pointwise
    (fun v : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)} => (peripheralStandardIntervalTwist n a b).sphere (v : OnePoint ℂ))
    (fun v : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)} => (v : OnePoint ℂ))
    (peripheralStandardModelSegment n x y
      (peripheral_standard_model_segment_upper n x y hx hy))
    (peripheralStandardModelSegment n y z
      (peripheral_standard_model_segment_upper n y z hy hz))
    (fun u => peripheral_standard_model_horizontal_fixed n a b x y
      (by simp [x, mr_centre]) (by simp [y]) u)
    (fun u => peripheral_standard_model_vertical_fixed n a b j hj y z
      (by simp [y]) (by simp [z]) u) t

end HodgeLean.Foundations.Program.G34Native
