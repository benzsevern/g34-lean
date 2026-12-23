module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianCollapseProofs
import Mathlib.Tactic.NormNum

/-! # Separation at one plumbing collapse

Implication from the scale bounds and opposite chain membership to separation
of a collapsed mark from a stationary mark.
-/

public section

namespace HodgeLean.Foundations.Program.G34Native

open MarkedPlumbingAtlasDefs

/-- A mark on the collapsed interval stays distinct from each stationary mark.
Source: G34 v1.5, Lemma 8.2 and Appendix A, inflated disks at the first split. -/
theorem plumbing_positions_ne_at_single_collapse (q : Fin 17 → ℂ) (k : Fin 17) (i j : Fin 20)
    (hq : ∀ l, ‖q l‖ ≤ (1001 / 1000 : ℝ))
    (hnz : ∀ l, l ≠ k → q l ≠ 0)
    (hi : k ∈ plumbingChain i) (hj : k ∉ plumbingChain j) :
    plumbingPosition (Function.update q k 0) i.val (plumbingChain i) ≠
      plumbingPosition (Function.update q k 0) j.val (plumbingChain j) :=
  plumbing_positions_ne_at_single_collapse_aux q k i j hq hnz hi hj

#print axioms plumbing_positions_ne_at_single_collapse

-- Interval 1 collapses label 0 to its midpoint; label 18 has no ancestors.
example :
    let q : Fin 17 → ℂ := fun _ ↦ 1
    let collapsed := Function.update q 1 0
    plumbingPosition collapsed (0 : Fin 20).val (plumbingChain 0) = (17 : ℂ) / 2 ∧
      plumbingPosition collapsed (18 : Fin 20).val (plumbingChain 18) = 18 ∧
      (17 : ℂ) / 2 ≠ 18 := by
  dsimp only
  refine ⟨?_, rfl, by norm_num⟩
  have hchain : plumbingChain 0 = [1, 0] := rfl
  rw [hchain, plumbingPosition, Function.update_self, zero_mul, add_zero, plumbingCenter]
  rw [show plumbingLeft 1 = 1 from rfl, show plumbingRight 1 = 18 from rfl]
  norm_num

end HodgeLean.Foundations.Program.G34Native
