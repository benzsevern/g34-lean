module

public import HodgeLean.Foundations.Program.G34Native.AttachmentAffineCoordinates

@[expose] public section

/-! # Quadratic edge coordinates on each model triangle -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The quadratic term attached to an edge vanishes on the other two faces.
Source: Hatcher, Algebraic Topology, §2.1; products of barycentric coordinates on a simplex. -/
theorem attachment_quadratic_face (c : Fin 3 → ℝ) (k : Fin 3) (t : unitInterval) :
    (∑ l : Fin 3, c l * ∏ j : Fin 2, (hg8_facePt k t).weights (l.succAbove j)) =
      c k * ((t : ℝ) * (1 - (t : ℝ))) := by
  rw [Finset.sum_eq_single k]
  · simp only [hg8_facePt_weight_succAbove, Fin.prod_univ_two,
      (hg8_homeomorphI_symm_weights t).1, (hg8_homeomorphI_symm_weights t).2]
    ring
  · intro l _ hl
    have hp : (∏ j : Fin 2, (hg8_facePt k t).weights (l.succAbove j)) = 0 := by
      rcases Fin.eq_self_or_eq_succAbove l k with h | ⟨j, hj⟩
      · exact False.elim (hl h.symm)
      · apply Finset.prod_eq_zero (Finset.mem_univ j)
        rw [← hj]
        exact hg8_facePt_weight_self k t
    rw [hp, mul_zero]
  · simp

#print axioms attachment_quadratic_face
end HodgeLean.Foundations.Program.G34Native
