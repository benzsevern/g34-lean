module

public import HodgeLean.Foundations.Program.G34Native.FlatHorizontalCompatibility

@[expose] public section

/-! # Injectivity of short horizontal shifts from flat-chart centres -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Two horizontal shifts by the same short real displacement have equal
starting points whenever their endpoints agree.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, translation charts. -/
theorem flat_horizontal_shift_injective
    {T : Type} [TopologicalSpace T] [T2Space T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] {θ : b3_HolForm ℂ T}
    (Fl Fl' : b3Unimod_Flat (by simp) θ) {y y' : T}
    (hy : y ∈ Fl.F.source) (hy' : y' ∈ Fl'.F.source)
    {R : ℝ} (hR : 0 < R)
    (hball : Metric.ball (Fl.F y) R ⊆ Fl.F.target)
    (hball' : Metric.ball (Fl'.F y') R ⊆ Fl'.F.target)
    {s : ℝ} (hs : |s| < R / 2)
    (he : Fl.F.symm (Fl.F y + (s : ℂ)) = Fl'.F.symm (Fl'.F y' + (s : ℂ))) :
    y = y' := by
  have hsR : |s| < R := by linarith
  have hm : Fl.F y + (s : ℂ) ∈ Fl.F.target := by
    apply hball
    simpa [Metric.mem_ball, dist_eq_norm] using hsR
  have hm' : Fl'.F y' + (s : ℂ) ∈ Fl'.F.target := by
    apply hball'
    simpa [Metric.mem_ball, dist_eq_norm] using hsR
  let z := Fl.F.symm (Fl.F y + (s : ℂ))
  have hz : z ∈ Fl.F.source := Fl.F.map_target hm
  have hz' : z ∈ Fl'.F.source := by
    rw [show z = Fl'.F.symm (Fl'.F y' + (s : ℂ)) from he]
    exact Fl'.F.map_target hm'
  have hFz : Fl.F z = Fl.F y + (s : ℂ) := Fl.F.right_inv hm
  have hFz' : Fl'.F z = Fl'.F y' + (s : ℂ) := by
    rw [show z = Fl'.F.symm (Fl'.F y' + (s : ℂ)) from he]
    exact Fl'.F.right_inv hm'
  have hb : Metric.ball (Fl.F z) (R / 2) ⊆ Fl.F.target := by
    intro q hq
    apply hball
    have hd : dist (Fl.F z) (Fl.F y) = |s| := by
      rw [hFz]
      simp [dist_eq_norm]
    have ht := dist_triangle q (Fl.F z) (Fl.F y)
    rw [Metric.mem_ball] at hq ⊢
    rw [hd] at ht
    linarith
  have hb' : Metric.ball (Fl'.F z) (R / 2) ⊆ Fl'.F.target := by
    intro q hq
    apply hball'
    have hd : dist (Fl'.F z) (Fl'.F y') = |s| := by
      rw [hFz']
      simp [dist_eq_norm]
    have ht := dist_triangle q (Fl'.F z) (Fl'.F y')
    rw [Metric.mem_ball] at hq ⊢
    rw [hd] at ht
    linarith
  have hi := flat_horizontal_chart_independent Fl Fl' hz hz'
    (by linarith : 0 < R / 2) hb hb' (s := -s) (by simpa using hs)
  rw [hFz, hFz'] at hi
  simpa [Fl.F.left_inv hy, Fl'.F.left_inv hy'] using hi

end HodgeLean.Foundations.Program.G34Native
