module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCircleHomotopy
public import HodgeLean.Foundations.Program.G34Native.PeripheralCenteredChart

@[expose] public section

/-! # Free homotopy between positive circles in different puncture charts -/

set_option maxHeartbeats 400000
noncomputable section
open Topology
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Positive circles from any two holomorphic charts at the same puncture are freely homotopic.
Source: `RiemannRochTop_sphere_charts_homotopy`, and offset deformation inside
an isolated puncture disk; Hatcher, Algebraic Topology, §1.3. -/
theorem peripheral_lasso_circle_maps_homotopic {B : Set (OnePoint ℂ)}
    (hB : B.Finite) {o : ↥Bᶜ} {b : OnePoint ℂ} (L M : PeripheralLasso B o b) :
    ContinuousMap.Homotopic
      (peripheralCoordinateCircle L L.offset L.offset_lt L.offset_ne)
      (peripheralCoordinateCircle M M.offset M.offset_lt M.offset_ne) := by
  obtain ⟨d, hdb, hd0, hdhol⟩ := peripheral_centered_inverse_chart b
  obtain ⟨r, hr, jL, gL, hjL, ⟨HL⟩⟩ := RiemannRochTop_sphere_charts_homotopy
    d L.chart b hdb L.center_mem hd0 L.center_zero hdhol L.holomorphic B hB
  obtain ⟨s, hs, jM, gM, hjM, ⟨HM⟩⟩ := RiemannRochTop_sphere_charts_homotopy
    d M.chart b hdb M.center_mem hd0 M.center_zero hdhol M.holomorphic B hB
  let η := min (min r s) (min L.radius M.radius)
  have hη : 0 < η := lt_min (lt_min hr hs)
    (lt_min ((norm_nonneg L.offset).trans_lt L.offset_lt)
      ((norm_nonneg M.offset).trans_lt M.offset_lt))
  let w : ℂ := ((η / 2 : ℝ) : ℂ)
  have hw0 : w ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [w]; positivity)
  have hwη : ‖w‖ < η := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hη)]
    linarith
  have hwr : ‖w‖ < r := hwη.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hws : ‖w‖ < s := hwη.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hwL : ‖w‖ < L.radius := hwη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hwM : ‖w‖ < M.radius := hwη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hne : ∀ z : {z : ℂ // ‖z‖ = 1}, (z : ℂ) * w ≠ 0 := by
    intro z
    exact mul_ne_zero (by intro hz; simpa only [hz, norm_zero, zero_ne_one] using z.property) hw0
  let iL : C({z : ℂ // ‖z‖ = 1}, {z : ℂ // ‖z‖ < r ∧ z ≠ 0}) :=
    ⟨fun z => ⟨(z : ℂ) * w,
      by simpa only [norm_mul, z.property, one_mul] using hwr, hne z⟩,
      (continuous_subtype_val.mul continuous_const).subtype_mk _⟩
  let iM : C({z : ℂ // ‖z‖ = 1}, {z : ℂ // ‖z‖ < s ∧ z ≠ 0}) :=
    ⟨fun z => ⟨(z : ℂ) * w,
      by simpa only [norm_mul, z.property, one_mul] using hws, hne z⟩,
      (continuous_subtype_val.mul continuous_const).subtype_mk _⟩
  have heL : jL.comp iL = peripheralCoordinateCircle L w hwL hw0 := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (hjL (iL z)).1
  have heM : jM.comp iM = peripheralCoordinateCircle M w hwM hw0 := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (hjM (iM z)).1
  have hmid : gL.comp iL = gM.comp iM := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact ((hjL (iL z)).2).trans ((hjM (iM z)).2).symm
  have h1 : ContinuousMap.Homotopic (jL.comp iL) (gL.comp iL) :=
    ⟨HL.compContinuousMap iL⟩
  have h2 : ContinuousMap.Homotopic (jM.comp iM) (gM.comp iM) :=
    ⟨HM.compContinuousMap iM⟩
  rw [heL] at h1
  rw [heM, ← hmid] at h2
  exact (peripheral_coordinate_circles_homotopic L L.offset w
    L.offset_lt hwL L.offset_ne hw0).trans ((h1.trans h2.symm).trans
      (peripheral_coordinate_circles_homotopic M M.offset w
        M.offset_lt hwM M.offset_ne hw0).symm)

#print axioms peripheral_lasso_circle_maps_homotopic

end HodgeLean.Foundations.Program.G34Native
