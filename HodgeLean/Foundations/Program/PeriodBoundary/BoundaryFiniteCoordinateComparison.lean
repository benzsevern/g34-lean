module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Finite coordinate comparison for boundary oscillation -/
noncomputable section
namespace HodgeLean.Foundations.Program

/-- Uniform bounds for one-coordinate changes on a finite coordinate cube
control its opposite vertices, using each coordinate at most once.
Source: Bourbaki, General Topology, ch. IX, §1, triangle inequality;
finite induction (`Finset.strongInductionOn`). -/
theorem boundary_finite_coordinate_comparison
    {ι X E : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace E]
    (f : (ι → X) → E) (y t : ι → X) (ε : ℝ)
    (hstep : ∀ x : ι → X, (∀ j, x j = y j ∨ x j = t j) → ∀ i,
      dist (f x) (f (Function.update x i (t i))) ≤ ε) :
    dist (f y) (f t) ≤ Fintype.card ι * ε := by
  classical
  have haux : ∀ S : Finset ι, ∀ x : ι → X,
      (∀ j, x j = y j ∨ x j = t j) → (∀ j, j ∉ S → x j = t j) →
      dist (f x) (f t) ≤ S.card * ε := by
    intro S
    refine Finset.strongInductionOn S ?_
    intro S ih
    intro x hvalues hfix
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi⟩ := hS
      have hnew : ∀ j, Function.update x i (t i) j = y j ∨
          Function.update x i (t i) j = t j := by
        intro j
        by_cases hji : j = i
        · subst j
          exact Or.inr (Function.update_self _ _ _)
        · simpa only [Function.update_of_ne hji] using hvalues j
      have hnewfix : ∀ j, j ∉ S.erase i → Function.update x i (t i) j = t j := by
        intro j hj
        by_cases hji : j = i
        · subst j
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne hji]
          exact hfix j (fun hmem ↦ hj (Finset.mem_erase.mpr ⟨hji, hmem⟩))
      have htail := ih (S.erase i) (Finset.erase_ssubset hi) _ hnew hnewfix
      have hcard : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
      calc
        _ ≤ dist (f x) (f (Function.update x i (t i))) +
            dist (f (Function.update x i (t i))) (f t) := dist_triangle _ _ _
        _ ≤ ε + (S.erase i).card * ε := add_le_add (hstep x hvalues i) htail
        _ = S.card * ε := by rw [← hcard]; push_cast; ring
    · have hxeq : x = t := by
        funext j
        exact hfix j (fun hj ↦ hS ⟨j, hj⟩)
      rw [hxeq, dist_self]
      have hcard : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
      rw [hcard, Nat.cast_zero, zero_mul]
  simpa only [Finset.card_univ] using haux Finset.univ y (fun _ ↦ Or.inl rfl) (by simp)

#print axioms boundary_finite_coordinate_comparison
end HodgeLean.Foundations.Program
