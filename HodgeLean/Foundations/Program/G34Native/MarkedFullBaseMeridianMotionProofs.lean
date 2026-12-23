module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotionDefs

public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion

theorem powered_meridian_supported_motion_tracks_aux {ι : Type*}
    (c : ℂ) (x : ι → ℂ) (moving stationary : Finset ι)
    (hm : moving.Nonempty) (hs : stationary.Nonempty)
    (hgap : ∀ i ∈ moving, ∀ j ∈ stationary, ‖x i - c‖ < ‖x j - c‖)
    (n : ℕ) (t : unitInterval) :
    let r := supportRadii c x moving stationary hm hs
    let F := supportedMotion c r n t
    r.1 < r.2 ∧ F OnePoint.infty = OnePoint.infty ∧
      (∀ i ∈ moving, F (x i : OnePoint ℂ) =
        (↑(c + Complex.exp (↑(((t : ℝ) * n) * (2 * Real.pi)) * Complex.I) * (x i - c)) :
          OnePoint ℂ)) ∧
      (∀ j ∈ stationary, F (x j : OnePoint ℂ) = (x j : OnePoint ℂ)) := by
  let d (i : ι) := ‖x i - c‖
  obtain ⟨i, hi, hei⟩ := Finset.exists_mem_eq_sup' hm d
  obtain ⟨j, hj, hej⟩ := Finset.exists_mem_eq_inf' hs d
  have hr : (moving.sup' hm d) < stationary.inf' hs d := by
    rw [hei, hej]
    exact hgap i hi j hj
  let a := peripheralAnnulusAngle (moving.sup' hm d) (stationary.inf' hs d)
  refine ⟨hr, rfl, ?_, ?_⟩
  · intro i hi
    change (↑(Complex.exp (↑(((t : ℝ) * n) * a ‖x i + -c‖) * Complex.I) *
      (x i + -c) + -(-c)) : OnePoint ℂ) = _
    simp only [neg_neg, ← sub_eq_add_neg]
    rw [show a ‖x i - c‖ = 2 * Real.pi from
        peripheral_annulus_angle_inner hr (Finset.le_sup' d hi), add_comm _ c]
  · intro j hj
    change (↑(Complex.exp (↑(((t : ℝ) * n) * a ‖x j + -c‖) * Complex.I) *
      (x j + -c) + -(-c)) : OnePoint ℂ) = _
    simp only [neg_neg, ← sub_eq_add_neg]
    rw [show a ‖x j - c‖ = 0 from
        peripheral_annulus_angle_outer hr (Finset.inf'_le d hj)]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, sub_add_cancel]

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion
