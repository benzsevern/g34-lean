module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalFixedDisks

@[expose] public section

/-! # An exterior model base and its connecting path -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every point in the upper half-plane avoids every standard puncture. -/
theorem peripheral_standard_upper_avoids (n : ℕ) (z : ℂ) (hz : 0 < z.im) :
    (z : OnePoint ℂ) ∉ Set.range (peripheralStandardBranch n) := by
  rintro ⟨j, hj⟩
  by_cases h : j.val < n + 1
  · rw [peripheralStandardBranch, dif_pos h] at hj
    have he := congrArg Complex.im (OnePoint.coe_injective hj)
    simp only [Complex.ofReal_im] at he
    linarith
  · rw [peripheralStandardBranch, dif_neg h] at hj
    exact OnePoint.coe_ne_infty z hj.symm

/-- A regular model base above all the standard interval annuli. -/
def peripheralStandardExteriorBase (n : ℕ) :
    {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)} :=
  ⟨((mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I : ℂ) : OnePoint ℂ),
    peripheral_standard_upper_avoids n _ (by
      simp [mr_centre]
      positivity)⟩

/-- The model base lies strictly beyond the outer boundary for every finite block. -/
theorem peripheral_standard_exterior_base_outer (n : ℕ) (a b : Fin (n + 1)) :
    peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b) <
      ‖mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I -
        peripheralStandardIntervalCenter n a b‖ := by
  have hm := (peripheral_interval_radius_margins (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)).2
  have hb : (b.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ b.isLt)
  have ha : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ht := Complex.abs_im_le_norm
    (mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I -
      peripheralStandardIntervalCenter n a b)
  have hi : (mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I -
      peripheralStandardIntervalCenter n a b).im = (n : ℝ) + 20 := by
    simp [mr_centre, peripheralStandardIntervalCenter]
  rw [hi, abs_of_nonneg (by positivity)] at ht
  dsimp [peripheralStandardIntervalRadius] at hm ⊢
  linarith

/-- Every interval twist fixes the exterior model base. -/
theorem peripheral_standard_exterior_base_fixed (n : ℕ) (a b : Fin (n + 1)) :
    (peripheralStandardIntervalTwist n a b).sphere
      (peripheralStandardExteriorBase n : OnePoint ℂ) = peripheralStandardExteriorBase n := by
  apply (peripheralStandardIntervalCoordinate n a b).injective
  rw [peripheral_standard_interval_twist_coordinate]
  change peripheralRadialSphere _ _
    (((mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I -
      peripheralStandardIntervalCenter n a b : ℂ) : OnePoint ℂ)) = _
  rw [peripheral_annulus_sphere_fixed (peripheral_interval_radii _ _).2.1 _ (by
    intro w hw
    have he := OnePoint.coe_injective hw
    subst w
    exact Or.inr (peripheral_standard_exterior_base_outer n a b).le)]
  rfl

/-- The same sphere twist viewed at the exterior model base. -/
def peripheralStandardExteriorIntervalTwist (n : ℕ) (a b : Fin (n + 1)) :
    PeripheralBasedHomeomorph (peripheralStandardBranch n) (peripheralStandardExteriorBase n) where
  sphere := (peripheralStandardIntervalTwist n a b).sphere
  branch := (peripheralStandardIntervalTwist n a b).branch
  base := peripheral_standard_exterior_base_fixed n a b

/-- The vertical connecting path stays in the upper half-plane; it need not
stay outside the annulus when the retained base is in the inner disk. -/
def peripheralStandardExteriorBasePath (n : ℕ) :
    Path (peripheralStandardBase n) (peripheralStandardExteriorBase n) where
  toFun t := ⟨((mr_centre + ((10 + (t : ℝ) * ((n : ℝ) + 10) : ℝ) : ℂ) *
    Complex.I : ℂ) : OnePoint ℂ), peripheral_standard_upper_avoids n _ (by
      simp [mr_centre]
      have ht := t.property.1
      positivity)⟩
  continuous_toFun := (OnePoint.continuous_coe.comp (by fun_prop)).subtype_mk _
  source' := by
    apply Subtype.ext
    simp [peripheralStandardBase, mr_basePoint]
  target' := by
    apply Subtype.ext
    simp only [peripheralStandardExteriorBase, Set.Icc.coe_one, one_mul]
    push_cast
    congr 2 <;> ring

end HodgeLean.Foundations.Program.G34Native
