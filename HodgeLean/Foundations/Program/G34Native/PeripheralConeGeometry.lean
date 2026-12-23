module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardTriangles

@[expose] public section

/-! # Coordinates of cones of arbitrary signed width -/

set_option maxHeartbeats 400000
noncomputable section
open Complex Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- Away from its infinity vertex, a cone has explicit real and imaginary coordinates. -/
theorem peripheral_cone_coordinates (k : ℝ) (hk : k ≠ 0)
    (a : StdSimplex ℝ (Fin 3)) (hS : 0 < a.weights 0 + a.weights 2) :
    ∃ w : ℂ, peripheralStandardCone k hk a = (w : OnePoint ℂ) ∧
      w.re + 11 / 2 = k * min (a.weights 0) (a.weights 2) /
        (a.weights 0 + a.weights 2) ^ 2 ∧
      w.im = 10 * (a.weights 0 - a.weights 2) / (a.weights 0 + a.weights 2) ^ 2 := by
  have hne : hg5_coneFun k a ≠ 0 := by
    rw [Ne, hg5_coneFun_zero_iff _ hk]
    exact hS.ne'
  refine ⟨_, by change hg5_chartInv (hg5_coneFun k a) = _; rw [hg5_chartInv_ne hne], ?_, ?_⟩
  · rw [add_re, hg5_coneFun_inv, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    simp [mr_centre]
    ring
  · rw [add_im, hg5_coneFun_inv, add_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    simp [mr_centre]

#print axioms peripheral_cone_coordinates

end HodgeLean.Foundations.Program.G34Native
