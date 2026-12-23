module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlasDefs
import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlasProofs
import Mathlib.Tactic.NormNum

public section

namespace HodgeLean.Foundations.Program.G34Native

open MarkedPlumbingAtlasDefs

theorem plumbing_positions_ne_at_single_collapse_aux (q : Fin 17 → ℂ) (k : Fin 17) (i j : Fin 20)
    (hq : ∀ l, ‖q l‖ ≤ (1001 / 1000 : ℝ))
    (hnz : ∀ l, l ≠ k → q l ≠ 0)
    (hi : k ∈ plumbingChain i) (hj : k ∉ plumbingChain j) :
    plumbingPosition (Function.update q k 0) i.val (plumbingChain i) ≠
      plumbingPosition (Function.update q k 0) j.val (plumbingChain j) := by
  apply MarkedPlumbingAtlasProofs.plumbing_positions_ne_of_common_scales
  · intro l
    by_cases hl : l = k
    · subst l
      rw [Function.update_self, norm_zero]
      norm_num
    · rw [Function.update_of_ne hl]
      exact hq l
  · intro heq
    exact hj (heq ▸ hi)
  · intro l _ hlj
    have hl : l ≠ k := fun heq ↦ hj (heq ▸ hlj)
    rw [Function.update_of_ne hl]
    exact hnz l hl

#print axioms plumbing_positions_ne_at_single_collapse_aux

end HodgeLean.Foundations.Program.G34Native
