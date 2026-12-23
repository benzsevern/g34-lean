module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLasso
public import HodgeLean.Foundations.Program.G34Native.PeripheralDiskPaths
public import HodgeLean.Foundations.Program.G34Native.PeripheralLoopConjugacy

@[expose] public section

/-! # Moving coordinate-circle offsets within an isolated puncture disk -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- The circle in an isolated chart, as a map from the unit norm circle.
Source: Hatcher, Algebraic Topology, §1.3, local peripheral circles. -/
def peripheralCoordinateCircle {B : Set (OnePoint ℂ)} {o : ↥Bᶜ} {b : OnePoint ℂ}
    (L : PeripheralLasso B o b) (w : ℂ) (hw : ‖w‖ < L.radius) (hw0 : w ≠ 0) :
    C({z : ℂ // ‖z‖ = 1}, ↥Bᶜ) :=
  ⟨fun z => ⟨L.chart.symm ((z : ℂ) * w), L.isolated _
    (by rw [norm_mul, z.property, one_mul]; exact hw)
    (mul_ne_zero (by intro hz; simpa only [hz, norm_zero, zero_ne_one] using z.property) hw0)⟩, by
    apply Continuous.subtype_mk
    apply L.chart.continuousOn_invFun.comp_continuous (by fun_prop)
    intro z
    apply L.ball_target
    simpa only [Metric.mem_ball, dist_zero_right, norm_mul, z.property, one_mul] using hw⟩

/-- Offsets of the same positive coordinate circle vary by a homotopy avoiding all marks. -/
theorem peripheral_coordinate_circles_homotopic {B : Set (OnePoint ℂ)} {o : ↥Bᶜ}
    {b : OnePoint ℂ} (L : PeripheralLasso B o b) (w v : ℂ)
    (hw : ‖w‖ < L.radius) (hv : ‖v‖ < L.radius) (hw0 : w ≠ 0) (hv0 : v ≠ 0) :
    ContinuousMap.Homotopic (peripheralCoordinateCircle L w hw hw0)
      (peripheralCoordinateCircle L v hv hv0) := by
  obtain ⟨q⟩ := peripheral_punctured_disk_path hw hv hw0 hv0
  have hsmall : ∀ p : unitInterval × {z : ℂ // ‖z‖ = 1},
      ‖(p.2 : ℂ) * (q p.1 : ℂ)‖ < L.radius := by
    intro p
    rw [norm_mul, p.2.property, one_mul]
    exact (q p.1).property.1
  have hne : ∀ p : unitInterval × {z : ℂ // ‖z‖ = 1},
      (p.2 : ℂ) * (q p.1 : ℂ) ≠ 0 := by
    intro p
    exact mul_ne_zero (by intro hz; simpa only [hz, norm_zero, zero_ne_one] using p.2.property)
      (q p.1).property.2
  refine ⟨{
    toFun := fun p => ⟨L.chart.symm ((p.2 : ℂ) * (q p.1 : ℂ)),
      L.isolated _ (hsmall p) (hne p)⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · apply Continuous.subtype_mk
    apply L.chart.continuousOn_invFun.comp_continuous (by fun_prop)
    intro p
    exact L.ball_target (by simpa only [Metric.mem_ball, dist_zero_right] using hsmall p)
  · intro z
    apply Subtype.ext
    change L.chart.symm ((z : ℂ) * (q 0 : ℂ)) = L.chart.symm ((z : ℂ) * w)
    rw [q.source]
  · intro z
    apply Subtype.ext
    change L.chart.symm ((z : ℂ) * (q 1 : ℂ)) = L.chart.symm ((z : ℂ) * v)
    rw [q.target]

#print axioms peripheralCoordinateCircle
#print axioms peripheral_coordinate_circles_homotopic

end HodgeLean.Foundations.Program.G34Native
