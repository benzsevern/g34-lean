module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAffineMarks

@[expose] public section

/-! # The standard arcs in the negative affine coordinate -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The actual standard arc in the coordinate placing its base below the punctures. -/
def peripheralStandardAffineArc (n : ℕ) (i : Fin (n + 2)) : C(unitInterval, ℂ) :=
  ⟨fun t => ⟨11 / 2 - (peripheralStandardWaist n i + 11 / 2) *
      (1 - |1 - 2 * (t : ℝ)|), 20 * (t : ℝ) - 10⟩,
    by simp only [Complex.mk_eq_add_mul_I]; fun_prop⟩

/-- The affine arcs project to the literal standard sphere arcs. -/
theorem peripheral_standard_affine_arc_projection (n : ℕ) (i : Fin (n + 2))
    (t : unitInterval) :
    ((-(peripheralStandardAffineArc n i t) : ℂ) : OnePoint ℂ) = peripheralStandardArc n i t := by
  simp only [peripheralStandardArc, hg5_face_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, hg5_wedge_face1]
  apply congrArg ((↑) : ℂ → OnePoint ℂ)
  apply Complex.ext <;> simp [peripheralStandardAffineArc] <;> ring

/-- The affine arcs avoid every affine puncture, including their endpoints. -/
theorem peripheral_standard_affine_arc_avoids (n : ℕ) (i : Fin (n + 2))
    (t : unitInterval) :
    peripheralStandardAffineArc n i t ∉ Set.range (peripheralStandardAffineMark n) := by
  intro h
  have hh := (peripheral_standard_affine_mark_mem n _).mp h
  rw [peripheral_standard_affine_arc_projection] at hh
  exact peripheral_standard_arc_avoids n i t hh

/-- The actual lower affine base point. -/
def peripheralStandardAffineBase (n : ℕ) :
    {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)} :=
  ⟨-mr_basePoint, by
    intro h
    have hh := (peripheral_standard_affine_mark_mem n _).mp h
    simp only [neg_neg] at hh
    exact (peripheralStandardBase n).2 hh⟩

/-- The actual upper affine endpoint. -/
def peripheralStandardAffineOther (n : ℕ) :
    {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)} :=
  ⟨-hg3_bottom, by
    intro h
    have hh := (peripheral_standard_affine_mark_mem n _).mp h
    simp only [neg_neg] at hh
    exact (peripheralStandardOther n).2 hh⟩

/-- The regular affine path with its literal endpoints. -/
def peripheralStandardAffinePath (n : ℕ) (i : Fin (n + 2)) :
    Path (peripheralStandardAffineBase n) (peripheralStandardAffineOther n) where
  toFun t := ⟨peripheralStandardAffineArc n i t, peripheral_standard_affine_arc_avoids n i t⟩
  continuous_toFun := (peripheralStandardAffineArc n i).continuous.subtype_mk _
  source' := by
    apply Subtype.ext
    apply Complex.ext <;>
      norm_num [peripheralStandardAffineArc, peripheralStandardAffineBase, mr_basePoint, mr_centre]
  target' := by
    apply Subtype.ext
    apply Complex.ext <;>
      norm_num [peripheralStandardAffineArc, peripheralStandardAffineOther, hg3_bottom, mr_centre]

/-- Affine path height is linear in the actual parameter. -/
theorem peripheral_standard_affine_path_im (n : ℕ) (i : Fin (n + 2)) (t : unitInterval) :
    (peripheralStandardAffinePath n i t : ℂ).im = 20 * (t : ℝ) - 10 := rfl

#print axioms peripheralStandardAffineArc
#print axioms peripheral_standard_affine_arc_projection
#print axioms peripheral_standard_affine_arc_avoids
#print axioms peripheralStandardAffineBase
#print axioms peripheralStandardAffineOther
#print axioms peripheralStandardAffinePath
#print axioms peripheral_standard_affine_path_im
end HodgeLean.Foundations.Program.G34Native
