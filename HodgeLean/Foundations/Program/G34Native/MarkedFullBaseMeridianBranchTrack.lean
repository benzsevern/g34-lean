module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlasDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlits

theorem powered_coordinate_branch_track_aux
    (q : Fin 17 → ℂ) (k : Fin 17) (u : ℂ) (j : Fin 20) :
    let chain := MarkedPlumbingAtlasDefs.plumbingChain j
    let x := MarkedPlumbingAtlasDefs.plumbingPosition q j.val chain
    let c := MarkedPlumbingAtlasDefs.plumbingPosition q
      (MarkedPlumbingAtlasDefs.plumbingCenter k) (chain.takeWhile (· != k))
    MarkedPlumbingAtlasDefs.plumbingPosition (Function.update q k (q k * u)) j.val chain =
      if k ∈ chain then c + u * (x - c) else x := by
  let x : ℂ := j.val
  let w := Function.update q k (q k * u)
  have track (chain : List (Fin 17)) (hchain : chain.Nodup) :
      MarkedPlumbingAtlasDefs.plumbingPosition w x chain =
        if k ∈ chain then
          MarkedPlumbingAtlasDefs.plumbingPosition q (MarkedPlumbingAtlasDefs.plumbingCenter k)
              (chain.takeWhile (· != k)) +
            u * (MarkedPlumbingAtlasDefs.plumbingPosition q x chain -
              MarkedPlumbingAtlasDefs.plumbingPosition q (MarkedPlumbingAtlasDefs.plumbingCenter k)
                (chain.takeWhile (· != k)))
        else MarkedPlumbingAtlasDefs.plumbingPosition q x chain := by
    induction chain with
    | nil => simp only [List.not_mem_nil, ite_false, MarkedPlumbingAtlasDefs.plumbingPosition]
    | cons i rest ih =>
      obtain ⟨hi, hr⟩ := List.nodup_cons.mp hchain
      have ht := ih hr
      by_cases hik : i = k
      · subst i
        rw [ite_eq_right hi] at ht
        have hprefix : (k :: rest).takeWhile (· != k) = [] := by
          simp [List.takeWhile_cons]
        rw [ite_eq_left List.mem_cons_self, hprefix]
        simp only [MarkedPlumbingAtlasDefs.plumbingPosition]
        rw [ht, show w k = q k * u from Function.update_self _ _ _]
        ring
      · have hwi : w i = q i := Function.update_of_ne hik _ _
        by_cases hk : k ∈ rest
        · rw [ite_eq_left hk] at ht
          have htest : (i != k) := bne_iff_ne.mpr hik
          have hprefix : (i :: rest).takeWhile (· != k) =
              i :: rest.takeWhile (· != k) := by
            simp [List.takeWhile_cons, htest]
          rw [ite_eq_left (List.mem_cons_of_mem _ hk), hprefix]
          simp only [MarkedPlumbingAtlasDefs.plumbingPosition, hwi, ht]
          ring
        · rw [ite_eq_right hk] at ht
          rw [ite_eq_right (fun h ↦ (List.mem_cons.mp h).elim (fun hki ↦ hik hki.symm) hk)]
          simp only [MarkedPlumbingAtlasDefs.plumbingPosition, hwi, ht]
  exact track _ (by fin_cases j <;> decide)

/-- Changing the phase of one powered coordinate rotates the retained branch
about the centre transported by its strict ancestors, with the other branches fixed.
Source: G34 v1.5, Lemma 8.2, affine plumbing coordinates; `plumbingPosition`. -/
theorem powered_coordinate_branch_track
    (q : Fin 17 → ℂ) (k : Fin 17) (u : ℂ) (j : Fin 20) :
    let chain := MarkedPlumbingAtlasDefs.plumbingChain j
    let x := MarkedPlumbingAtlasDefs.plumbingPosition q j.val chain
    let c := MarkedPlumbingAtlasDefs.plumbingPosition q
      (MarkedPlumbingAtlasDefs.plumbingCenter k) (chain.takeWhile (· != k))
    MarkedPlumbingAtlasDefs.plumbingPosition (Function.update q k (q k * u)) j.val chain =
      if k ∈ chain then c + u * (x - c) else x :=
  powered_coordinate_branch_track_aux q k u j

#print axioms powered_coordinate_branch_track_aux
#print axioms powered_coordinate_branch_track

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlits
