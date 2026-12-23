module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAffineComparison
public import HodgeLean.Foundations.Program.G34Native.PeripheralSphereHalfplanePaths

@[expose] public section

/-! # Affine height of the actual punctured standard sphere -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Height in the positive standard affine coordinate. -/
def peripheralStandardHeight (n : ℕ)
    (v : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)}) : ℝ :=
  -(((Classical.choose (peripheral_standard_affine_homeomorph n)).symm v : ℂ).im)

/-- At every finite sphere point the chart height is its literal imaginary coordinate. -/
theorem peripheral_standard_height_coe (n : ℕ)
    (v : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)})
    (z : ℂ) (hv : (v : OnePoint ℂ) = (z : OnePoint ℂ)) :
    peripheralStandardHeight n v = z.im := by
  let J := Classical.choose (peripheral_standard_affine_homeomorph n)
  have hJ := Classical.choose_spec (peripheral_standard_affine_homeomorph n)
  have he : ((-(J.symm v : ℂ) : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) :=
    (hJ (J.symm v)).symm.trans
      ((congrArg Subtype.val (J.apply_symm_apply v)).trans hv)
  have hi := congrArg Complex.im (OnePoint.coe_injective he)
  exact hi

/-- Weak upper or lower detours in the sphere retain the original path classes. -/
theorem peripheral_standard_height_paths_homotopic {n : ℕ}
    {x y : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)}}
    (p q : Path x y) (ε : ℝ) (hε : ε ≠ 0)
    (hp : ∀ t, 0 ≤ ε * peripheralStandardHeight n (p t))
    (hq : ∀ t, 0 ≤ ε * peripheralStandardHeight n (q t)) : p.Homotopic q := by
  let J := Classical.choose (peripheral_standard_affine_homeomorph n)
  apply peripheral_chart_halfplane_paths_homotopic
    (Set.range (peripheralStandardAffineMark n))
    (by rintro z ⟨j, rfl⟩; exact peripheral_standard_affine_mark_im n j)
    J p q (-ε) (neg_ne_zero.mpr hε)
  · intro t
    simpa only [peripheralStandardHeight, neg_mul, mul_neg] using hp t
  · intro t
    simpa only [peripheralStandardHeight, neg_mul, mul_neg] using hq t

end HodgeLean.Foundations.Program.G34Native
