module

public import HodgeLean.Foundations.Program.G34Native.PeripheralMinimalConjugators

@[expose] public section

/-! # Literal retention of positive words in the free group -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A product of positive letters has exactly its displayed reduced word. -/
theorem peripheral_positive_free_product_word {α : Type} [DecidableEq α] (l : List α) :
    ((l.map FreeGroup.of).prod).toWord = l.map (fun a => (a, true)) := by
  have hred : ∀ l : List α, FreeGroup.IsReduced (l.map (fun a => (a, true))) := by
    intro l
    induction l with
    | nil => exact FreeGroup.IsReduced.nil
    | cons a l ih =>
        cases l with
        | nil => exact FreeGroup.IsReduced.singleton
        | cons b l => exact FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => rfl, ih⟩
  have hmk : ∀ l : List α, FreeGroup.mk (l.map (fun a => (a, true))) =
      (l.map FreeGroup.of).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [← ih, FreeGroup.of, FreeGroup.mul_mk]
        rfl
  rw [← hmk, FreeGroup.toWord_mk, (hred l).reduce_eq]

/-- Positive free products retain their entire ordered list of letters. -/
theorem peripheral_positive_free_product_injective {α : Type} [DecidableEq α] :
    Function.Injective (fun l : List α => (l.map FreeGroup.of).prod) := by
  intro l k h
  have hw := congrArg FreeGroup.toWord h
  rw [peripheral_positive_free_product_word, peripheral_positive_free_product_word] at hw
  have hf := congrArg (List.map Prod.fst) hw
  simpa only [List.map_map, Function.comp_def, List.map_id'] using hf

/-- A permutation retaining the literal positive boundary word fixes every index. -/
theorem peripheral_free_permutation_boundary {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : (List.ofFn (fun j => FreeGroup.of (σ j))).reverse.prod =
      (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod) : σ = Equiv.refl _ := by
  have hp : ((List.ofFn (fun j => σ j)).reverse.map FreeGroup.of).prod =
      ((List.ofFn (fun j : Fin n => j)).reverse.map FreeGroup.of).prod := by
    simpa only [List.map_reverse, List.map_ofFn, Function.comp_def] using h
  have hl := List.reverse_injective (peripheral_positive_free_product_injective hp)
  have hf := List.ofFn_injective hl
  exact Equiv.ext (fun j => congrFun hf j)

end HodgeLean.Foundations.Program.G34Native
