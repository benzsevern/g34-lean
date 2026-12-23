module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardTriangles

@[expose] public section

/-! # The arc face of a cone of arbitrary width -/

set_option maxHeartbeats 400000
noncomputable section
open Complex Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- The cone and wedge have the same arc face for every noncentral crossing point. -/
theorem peripheral_cone_wedge_face1 (u v : ℝ) (hu : u + 11 / 2 ≠ 0) :
    hg5_face (peripheralStandardCone (2 * (u + 11 / 2)) (mul_ne_zero two_ne_zero hu)) 1 =
      hg5_face ((⟨((↑) : ℂ → OnePoint ℂ), OnePoint.continuous_coe⟩ : C(ℂ, OnePoint ℂ)).comp
        (hg5_wedge u v)) 1 := by
  apply ContinuousMap.ext
  intro t
  change hg5_chartInv (hg5_coneFun (2 * (u + 11 / 2))
      (StdSimplex.map (1 : Fin 3).succAbove (StdSimplex.homeomorphI.symm t))) =
    ((hg5_wedge u v (StdSimplex.map (1 : Fin 3).succAbove (StdSimplex.homeomorphI.symm t)) : ℂ) : OnePoint ℂ)
  rw [hg5_coneFun, hg5_face_w0, hg5_face_w2, hg5_wedge_face1]
  simp only [↓reduceIte, Fin.reduceEq]
  rw [show (1 : ℝ) - t + t = 1 by ring, one_pow, Complex.ofReal_one]
  set D : ℂ := ((2 * (u + 11 / 2) * min (1 - (t : ℝ)) t : ℝ) : ℂ) +
    ((10 * (1 - (t : ℝ) - t) : ℝ) : ℂ) * I with hD
  have hD0 : D ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    simp [hD] at him hre
    have ht : (t : ℝ) = 1 / 2 := by linarith
    rw [ht] at hre
    norm_num at hre
    exact hu hre
  rw [one_div, hg5_chartInv_ne (inv_ne_zero hD0), inv_inv]
  congr 1
  apply Complex.ext
  · simp only [hD, mr_centre, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
      div_ofNat_re]
    norm_num
    linear_combination (u + 11 / 2) * hg5_two_min (t : ℝ)
  · simp [hD, mr_centre]
    ring

#print axioms peripheral_cone_wedge_face1

end HodgeLean.Foundations.Program.G34Native
