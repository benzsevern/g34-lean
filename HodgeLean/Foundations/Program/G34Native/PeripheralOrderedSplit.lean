module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions
public import Mathlib.Data.List.Sort

@[expose] public section

/-! # Ordered cuts of a peripheral list -/

set_option maxHeartbeats 400000
namespace HodgeLean.Foundations.Program.G34Native

/-- A downward predicate cuts an ordered list into two consecutive filtered pieces. -/
theorem peripheral_ordered_filter_split {ι : Type} [LinearOrder ι]
    (l : List ι) (hl : l.Pairwise (· ≤ ·)) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ x y, x ≤ y → p y → p x) :
    l.filter (fun x => decide (p x)) ++ l.filter (fun x => decide (¬ p x)) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hl
      by_cases hpx : p x
      · simp only [List.filter_cons, hpx, decide_true, decide_false, Bool.true_eq,
          Bool.false_eq_true, ite_true, ite_false, List.cons_append]
        exact congrArg (List.cons x) (ih ht)
      · have hn : ∀ y ∈ l, ¬ p y := fun y hy hpy => hpx (hp x y (hx y hy) hpy)
        have hnil : l.filter (fun y => decide (p y)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          simp only [hn y hy, decide_false, Bool.false_eq_true, not_false_eq_true]
        have hall : l.filter (fun y => decide (¬ p y)) = l := by
          apply List.filter_eq_self.mpr
          intro y hy
          exact decide_eq_true (hn y hy)
        simp only [List.filter_cons, hpx, not_false_eq_true, decide_false, decide_true, Bool.false_eq_true,
          ite_false, ite_true, hnil, hall, List.nil_append]

end HodgeLean.Foundations.Program.G34Native
