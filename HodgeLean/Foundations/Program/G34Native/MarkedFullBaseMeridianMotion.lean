module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotionProofs
import Mathlib.Tactic.Ring

/-! # Powered motion on a separated finite configuration

Implication from a pairwise radial gap to a supported motion of the labelled marks.
-/

public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion

/-- The explicitly supported motion evaluates to the powered branch tracks.
Source: G34 v1.5, Lemma 8.2; Farb–Margalit, A Primer on Mapping Class Groups, §3.1. -/
theorem powered_meridian_supported_motion_tracks {ι : Type*}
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
      (∀ j ∈ stationary, F (x j : OnePoint ℂ) = (x j : OnePoint ℂ)) :=
  powered_meridian_supported_motion_tracks_aux c x moving stationary hm hs hgap n t

-- Centre 2, radii 1 and 3, two turns at time 1/8 give a positive quarter turn.
example :
    let t : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
    let x : Bool → ℂ := fun i ↦ if i then 3 else 5
    let r := supportRadii 2 x {true} {false} (by simp) (by simp)
    (supportedMotion 2 r 2 t (x true : OnePoint ℂ) = ((2 + Complex.I : ℂ) : OnePoint ℂ)) ∧
    (2 + Complex.exp (↑(((t : ℝ) * (2 : ℕ)) * (2 * Real.pi)) * Complex.I) * (x true - 2)
      = 2 + Complex.I) ∧
    (supportedMotion 2 r 2 t (x false : OnePoint ℂ) = (x false : OnePoint ℂ)) ∧
    (2 + Complex.I ≠ (2 - Complex.I : ℂ)) := by
  dsimp only
  have hr : supportRadii 2 (fun i : Bool ↦ if i then 3 else 5)
      {true} {false} (by simp) (by simp) = (1, 3) := by
    simp only [supportRadii, Finset.sup'_singleton, Finset.inf'_singleton, ite_true, Bool.false_eq_true, ite_false]
    rw [show (3 : ℂ) - 2 = 1 by norm_num, show (5 : ℂ) - 2 = 3 by norm_num,
      norm_one, Complex.norm_ofNat]
  rw [hr]
  have hangle : (↑(((1 / 8 : ℝ) * (2 : ℕ)) * (2 * Real.pi)) : ℂ) * Complex.I =
      (Real.pi : ℂ) / 2 * Complex.I := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (↑(Complex.exp (↑(((1 / 8 : ℝ) * (2 : ℕ)) *
      peripheralAnnulusAngle 1 3 ‖(3 : ℂ) + -2‖) * Complex.I) * (3 + -2) + -(-2)) :
        OnePoint ℂ) = _
    have hnorm : ‖(3 : ℂ) + -2‖ ≤ (1 : ℝ) := by
      rw [show (3 : ℂ) + -2 = 1 by norm_num, norm_one]
    rw [peripheral_annulus_angle_inner (by norm_num) hnorm, hangle,
      Complex.exp_pi_div_two_mul_I]
    congr 1
    ring
  · rw [hangle, Complex.exp_pi_div_two_mul_I, if_pos rfl]
    ring
  · change (↑(Complex.exp (↑(((1 / 8 : ℝ) * (2 : ℕ)) *
      peripheralAnnulusAngle 1 3 ‖(5 : ℂ) + -2‖) * Complex.I) * (5 + -2) + -(-2)) :
        OnePoint ℂ) = _
    have hnorm : (3 : ℝ) ≤ ‖(5 : ℂ) + -2‖ := by
      rw [show (5 : ℂ) + -2 = 3 by norm_num, Complex.norm_ofNat]
    rw [peripheral_annulus_angle_outer (by norm_num) hnorm]
    norm_num
  · intro h
    have he := congrArg Complex.im h
    norm_num at he

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion
