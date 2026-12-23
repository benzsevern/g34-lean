module

public import HodgeLean.Foundations.Library.Hilbert.RegularitySteps

@[expose] public section

/-! # The remaining native regularity multiplication statement

Open: higher Koszul descent to global sections in projective dimension at least
two. Checked: local coordinate lifting, the first Koszul kernel, top-degree
persistence, and closed lifting one degree below top are established in the imports.
No proposition abbreviates this statement or a step of its proof.
-/

noncomputable section
open ProjSpaceCech

namespace HodgeLean.Foundations.Library.Hilbert

/-- Open: multiplication on native global sections in every degree above a
regularity bound. This is the remaining cohomological input for generation;
saturation and the comparison with actual polynomial equations are handled by
its consumer, not assumed in this native statement.
Source: Nitsure, Construction of Hilbert and Quot Schemes, Lemma 2.1(a),(b);
Mumford, Lectures on Curves on an Algebraic Surface, Lecture 14. -/
theorem regularity_global_multiplication_aux (n : ℕ)
    (D : GradedModule ℂ (n + 2)) (m : ℕ)
    (hreg : ∀ i : ℕ, 0 < i →
      Subsingleton (GradedModule.H (D.shift ((m : ℤ) - i)) i)) :
    ∀ d : ℕ, m ≤ d → Function.Surjective (globalCoordinateSum D (d : ℤ)) := by
  intro d hd
  have hp : ∀ k : ℕ, ∀ i : ℕ, 0 < i →
      Subsingleton (GradedModule.H (D.shift (((m + k : ℕ) : ℤ) - i)) i) := by
    intro k
    induction k with
    | zero => simpa only [Nat.add_zero] using hreg
    | succ k ih =>
      simpa only [Nat.add_succ] using native_regularity_successor_aux D (m + k) ih
  have heq : m + (d - m) = d := Nat.add_sub_of_le hd
  have hrd := hp (d - m)
  rw [heq] at hrd
  exact native_regular_degree_multiplication_aux D d hrd

#print axioms regularity_global_multiplication_aux

end HodgeLean.Foundations.Library.Hilbert
