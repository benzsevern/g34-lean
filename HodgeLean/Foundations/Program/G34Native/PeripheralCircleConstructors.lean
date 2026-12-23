module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLasso

@[expose] public section

/-! # Retaining affine and infinity circles as geometric lassos -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- An isolated affine positive circle and its stem give the literal geometric lasso.
Source: `RiemannRochTop_affine_centered_chart`; Hatcher §1.3. -/
theorem peripheral_affine_circle (B : Set (OnePoint ℂ)) (a : ℂ) (R : ℝ)
    (ha : ∀ z : ℂ, ‖z‖ < R → z ≠ 0 → ((a + z : ℂ) : OnePoint ℂ) ∉ B)
    (w : ℂ) (hw : ‖w‖ < R) (hw0 : w ≠ 0)
    {o y : ↥Bᶜ} (k : Path o y) (d : Path y y)
    (hd : ∀ t, (d t : OnePoint ℂ) =
      ((a + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w : ℂ) : OnePoint ℂ)) :
    ∃ L : PeripheralLasso B o a,
      L.loop = k.trans (d.trans k.symm) := by
  obtain ⟨e, hea, he0, heT, heinv, he⟩ := RiemannRochTop_affine_centered_chart a
  refine ⟨{
    chart := e
    center_mem := hea
    center_zero := he0
    holomorphic := he
    radius := R
    ball_target := by rw [heT]; exact Set.subset_univ _
    isolated := fun z hz hz0 => by rw [heinv]; exact ha z hz hz0
    offset := w
    offset_ne := hw0
    offset_lt := hw
    circleBase := y
    stem := k
    circle := d
    circle_eq := fun t => by rw [heinv]; exact hd t }, rfl⟩

/-- Reversing an outer affine circle gives a positive circle in the coordinate at infinity.
The actual path and stem are retained, including the orientation reversal.
Source: `RiemannRochTop_inverse_affine_chart`, `RiemannRochTop_positive_turn_reverse`;
Hatcher §1.3. -/
theorem peripheral_infinity_circle (B : Set (OnePoint ℂ)) (a : ℂ) (R : ℝ)
    (ha : ∀ z : ℂ, ‖z‖ < R → z ≠ 0 → ((a + z⁻¹ : ℂ) : OnePoint ℂ) ∉ B)
    (w : ℂ) (hw : ‖w⁻¹‖ < R) (hw0 : w ≠ 0)
    {o y : ↥Bᶜ} (k : Path o y) (d : Path y y)
    (hd : ∀ t, (d t : OnePoint ℂ) =
      ((a + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w : ℂ) : OnePoint ℂ)) :
    ∃ L : PeripheralLasso B o OnePoint.infty,
      L.loop = k.trans (d.symm.trans k.symm) := by
  obtain ⟨e, heinf, he0, heT, _, heinv, he⟩ := RiemannRochTop_inverse_affine_chart a
  refine ⟨{
    chart := e
    center_mem := heinf
    center_zero := he0
    holomorphic := he
    radius := R
    ball_target := by rw [heT]; exact Set.subset_univ _
    isolated := fun z hz hz0 => by rw [heinv z hz0]; exact ha z hz hz0
    offset := w⁻¹
    offset_ne := inv_ne_zero hw0
    offset_lt := hw
    circleBase := y
    stem := k
    circle := d.symm
    circle_eq := ?_ }, rfl⟩
  intro t
  rw [heinv _ (mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero hw0))]
  change (d (unitInterval.symm t) : OnePoint ℂ) = _
  rw [hd, RiemannRochTop_positive_turn_reverse, mul_inv_rev, inv_inv]
  congr 1
  ring

#print axioms peripheral_affine_circle
#print axioms peripheral_infinity_circle
end HodgeLean.Foundations.Program.G34Native
