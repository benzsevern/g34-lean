module

public import HodgeLean.Foundations.Library.Hilbert.WordCochains

@[expose] public section

/-! # Removing the higher coordinate obstructions by regularity -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Closed coordinate relations lift to closed words along the regularity diagonal.
Source: Nitsure §2, Lemma 2.1; the coordinate Koszul/Čech argument of
Mumford, Lectures on Curves on an Algebraic Surface, Lecture 14. -/
theorem closed_word_relation_lift {n : ℕ} (D : GradedModule ℂ n) (m : ℤ)
    (hreg : ∀ j : ℕ, 0 < j → Subsingleton (GradedModule.H (D.shift (m - j)) j))
    (i : ℕ) : ∀ k : ℕ,
    ∀ a : CoordinateWords (Fin (n + 1))
      (GradedModule.cochain (D.shift (m - i + 1)) i) (k + 1),
    wordHorizontal D (m - i + 1) k i a = 0 →
    wordVertical D (m - i + 1) (k + 1) i a = 0 →
    ∃ b : CoordinateWords (Fin (n + 1)) (GradedModule.cochain (D.shift (m - i)) i) (k + 2),
      wordHorizontal D (m - i) (k + 1) i b = a ∧
      wordVertical D (m - i) (k + 2) i b = 0 := by
  classical
  induction hq : n + 1 - i using Nat.strong_induction_on generalizing i with
  | ind q ih =>
    intro k
    by_cases hi : n < i
    · intro a ha hac
      haveI : IsEmpty (Idx n i) := Idx.isEmpty_of_lt n hi
      haveI : Subsingleton (GradedModule.cochain (D.shift (m - i + 1)) i) := inferInstance
      haveI := CoordinateWords.subsingleton_of_subsingleton
        (ι := Fin (n + 1)) (V := GradedModule.cochain (D.shift (m - i + 1)) i) (k + 1)
      exact ⟨0, by rw [map_zero]; exact Subsingleton.elim _ _, by rw [map_zero]⟩
    · generalize hp : m - (i + 1 : ℕ) = p
      have ht : m - i = p + 1 := by push_cast at hp; omega
      rw [ht]
      intro a ha hac
      obtain ⟨w, hw⟩ := wordHorizontal_exact D (p + 1) k i a ha
      have hnext := ih (n + 1 - (i + 1)) (by omega) (i + 1) rfl (k + 1)
      rw [hp] at hnext
      have hrel : wordHorizontal D (p + 1) (k + 1) (i + 1)
          (wordVertical D (p + 1) (k + 2) i w) = 0 := by
        rw [← word_square_commutes, hw, hac]
      obtain ⟨c, hc, hcc⟩ := hnext (wordVertical D (p + 1) (k + 2) i w)
        hrel (wordVertical_sq D (p + 1) (k + 2) i w)
      haveI : Subsingleton (GradedModule.H (D.shift p) (i + 1)) := by
        rw [← hp]
        exact hreg (i + 1) (by omega)
      obtain ⟨u, hu⟩ := wordPrimitive D p (k + 3) i c hcc
      refine ⟨w - wordHorizontal D p (k + 2) i u, ?_, ?_⟩
      · rw [map_sub, hw, wordHorizontal_sq, sub_zero]
      · rw [map_sub, word_square_commutes, hu, hc, sub_self]

#print axioms closed_word_relation_lift
end HodgeLean.Foundations.Library.Hilbert
