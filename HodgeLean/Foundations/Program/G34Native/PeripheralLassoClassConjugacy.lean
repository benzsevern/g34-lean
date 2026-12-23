module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCircleComparison

@[expose] public section

/-! # The conjugacy class of a positive peripheral lasso -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- One positive turn of the unit norm circle. -/
def peripheralUnitTurn :
    Path (⟨1, norm_one⟩ : {z : ℂ // ‖z‖ = 1}) ⟨1, norm_one⟩ where
  toFun t := ⟨Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I),
    Complex.norm_exp_ofReal_mul_I _⟩
  continuous_toFun := (by fun_prop : Continuous (fun t : unitInterval =>
    Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp [Complex.exp_two_pi_mul_I])

/-- Positive holomorphic peripheral lassos at one puncture represent conjugate based classes.
Source: Hatcher, Algebraic Topology, §1.3, peripheral free homotopy classes;
`RiemannRochTop_sphere_charts_homotopy` supplies the chart comparison. -/
theorem peripheral_lassos_isConj {B : Set (OnePoint ℂ)} (hB : B.Finite)
    {o : ↥Bᶜ} {b : OnePoint ℂ} (L M : PeripheralLasso B o b) :
    IsConj (FundamentalGroup.fromPath ⟦L.loop⟧)
      (FundamentalGroup.fromPath ⟦M.loop⟧) := by
  let f := peripheralCoordinateCircle L L.offset L.offset_lt L.offset_ne
  let g := peripheralCoordinateCircle M M.offset M.offset_lt M.offset_ne
  let x : {z : ℂ // ‖z‖ = 1} := ⟨1, norm_one⟩
  have hf : f x = L.circleBase := by
    apply Subtype.ext
    change L.chart.symm ((1 : ℂ) * L.offset) = (L.circleBase : OnePoint ℂ)
    rw [one_mul]
    calc
      L.chart.symm L.offset = (L.circle 0 : OnePoint ℂ) := by
        simpa only [Set.Icc.coe_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
          one_mul] using (L.circle_eq 0).symm
      _ = L.circleBase := congrArg Subtype.val L.circle.source
  have hg : g x = M.circleBase := by
    apply Subtype.ext
    change M.chart.symm ((1 : ℂ) * M.offset) = (M.circleBase : OnePoint ℂ)
    rw [one_mul]
    calc
      M.chart.symm M.offset = (M.circle 0 : OnePoint ℂ) := by
        simpa only [Set.Icc.coe_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
          one_mul] using (M.circle_eq 0).symm
      _ = M.circleBase := congrArg Subtype.val M.circle.source
  let k : Path o (f x) := L.stem.cast rfl hf
  let l : Path o (g x) := M.stem.cast rfl hg
  have hc : (peripheralUnitTurn.map f.continuous).cast hf.symm hf.symm = L.circle := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (L.circle_eq t).symm
  have hd : (peripheralUnitTurn.map g.continuous).cast hg.symm hg.symm = M.circle := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (M.circle_eq t).symm
  have hL : k.trans ((peripheralUnitTurn.map f.continuous).trans k.symm) = L.loop := by
    change k.trans ((peripheralUnitTurn.map f.continuous).trans k.symm) =
      L.stem.trans (L.circle.trans L.stem.symm)
    rw [← hc]
    rfl
  have hM : l.trans ((peripheralUnitTurn.map g.continuous).trans l.symm) = M.loop := by
    change l.trans ((peripheralUnitTurn.map g.continuous).trans l.symm) =
      M.stem.trans (M.circle.trans M.stem.symm)
    rw [← hd]
    rfl
  obtain ⟨H⟩ := peripheral_lasso_circle_maps_homotopic hB L M
  have h := peripheral_loop_square_conjugacy k l
    (peripheralUnitTurn.map f.continuous) (peripheralUnitTurn.map g.continuous)
    (H.evalAt x) (Path.Homotopic.map_trans_evalAt H peripheralUnitTurn)
  rw [hL, hM] at h
  exact h

#print axioms peripheralUnitTurn
#print axioms peripheral_lassos_isConj

end HodgeLean.Foundations.Program.G34Native
