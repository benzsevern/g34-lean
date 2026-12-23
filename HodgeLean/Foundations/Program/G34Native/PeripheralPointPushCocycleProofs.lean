module
-- shake: keep-all

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.List.FinRange

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

theorem peripheral_interval_cocycle_aux
    {G V : Type*} [Group G] [AddCommGroup V] {r : ℕ}
    (F : G →* G)
    (ρ : G →* Multiplicative (AddAut V)) (u : G → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (δ : Fin r → G) (left right : Fin r) (turns : ℕ)
    (t : Fin r) (lasso : G) (hmark : lasso = δ t)
    (hword : ∀ s,
      let w := if left ≤ s ∧ s ≤ right then
        (List.prod (((List.finRange _).filter (fun j => left ≤ j ∧ j ≤ right)).reverse.map δ)) ^ turns
        else 1
      F (δ s) = w⁻¹ * δ s * w) :
    let w := if left ≤ t ∧ t ≤ right then
      (List.prod (((List.finRange _).filter (fun j => left ≤ j ∧ j ≤ right)).reverse.map δ)) ^ turns
      else 1
    ∃ lifted : G, F lifted = lasso ∧
      u lifted = u w + (ρ w).toAdd (u (δ t) + (ρ (δ t)).toAdd (u (w⁻¹))) := by
  intro w
  have hconj : ∀ (L : List (Fin r)) (g : G), (∀ s ∈ L, F (δ s) = g⁻¹ * δ s * g) →
      F (L.map δ).prod = g⁻¹ * (L.map δ).prod * g := by
    intro L g hL
    induction L with
    | nil => simp only [List.map_nil, List.prod_nil, map_one, mul_one, inv_mul_cancel]
    | cons a L ih =>
      rw [List.map_cons, List.prod_cons, map_mul, hL a List.mem_cons_self,
        ih (fun s hs => hL s (List.mem_cons_of_mem a hs))]
      simp only [mul_assoc, mul_inv_cancel_left]
  have hFw : F w = w := by
    by_cases ht : left ≤ t ∧ t ≤ right
    · have hw : w = (List.prod (((List.finRange r).filter
          (fun j => left ≤ j ∧ j ≤ right)).reverse.map δ)) ^ turns := if_pos ht
      rw [hw]
      have hP := hconj (((List.finRange r).filter (fun j => left ≤ j ∧ j ≤ right)).reverse)
        ((List.prod (((List.finRange r).filter
          (fun j => left ≤ j ∧ j ≤ right)).reverse.map δ)) ^ turns) (by
          intro s hs
          have hs' : left ≤ s ∧ s ≤ right := by
            simpa only [List.mem_reverse, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq] using hs
          have h := hword s
          dsimp only at h
          rwa [if_pos hs'] at h)
      generalize (List.prod (((List.finRange r).filter
          (fun j => left ≤ j ∧ j ≤ right)).reverse.map δ)) = P at hP ⊢
      rw [map_pow, hP, mul_assoc, (Commute.self_pow P turns).eq, inv_mul_cancel_left]
    · have hw : w = 1 := if_neg ht
      rw [hw, map_one]
  have hδ : F (δ t) = w⁻¹ * δ t * w := hword t
  refine ⟨w * δ t * w⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, hFw, hδ, hmark]
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  · rw [mul_assoc, hu, hu]

end HodgeLean.Foundations.Program.G34Native
