module

public import HodgeLean.Foundations.Program.G32Native.PELAnalyticFamilySelectionProofs

public section

/-! # A member of an analytic family with the full PEL group

A family of internal decompositions on one rational space is indexed by a real
coordinate space, and its circle matrices are real-analytic in the parameter.
A rational form is orthogonal for the pieces and finitely many rational
operators preserve them. If the grading operators of the members span the
complexified skew centralizer, some member has the connected PEL group as its
Hodge group. The statement gives one parameter and does not claim density.
-/

open scoped TensorProduct
open HodgeLean.Foundations.Abdulali (skewCentralizerOfFamily)

namespace HodgeLean.Foundations.Program.GeneralTypeIII

/-- An analytic family whose grading operators span the complexified skew
centralizer has a member whose Hodge group is the connected PEL group.
Source: Abdulali, Internat. J. Math. 10 (1999), 667–675, §2.5 and §4, p. 673;
G34, Hexagon v1.5, Corollary `cor:typeIII`, TeX line 639. The
selection of a parameter and the comparison of the groups are shown here. -/
theorem exists_hodgeGroup_eq_pelGenericGroup
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n m k : ℕ}
    (b : Module.Basis (Fin n) ℚ V) (E : LinearMap.BilinForm ℚ V)
    (F : Fin k → Module.End ℚ V)
    (H : (Fin m → ℝ) → ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hH : ∀ t, DirectSum.IsInternal (H t))
    (hAn : ∀ (z : Circle) (i j : Fin n), AnalyticOnNhd ℝ
      (fun t => (g2h_circleMat (H t) (hH t) b z).val i j) Set.univ)
    (hE : ∀ t, ∀ p q r s : ℤ, ∀ x ∈ H t (p, q), ∀ y ∈ H t (r, s),
      p - q + (r - s) ≠ 0 → E.baseChange ℂ x y = 0)
    (hF : ∀ t i pq x, x ∈ H t pq → (F i).baseChange ℂ x ∈ H t pq)
    (hSpan : complexSpan (skewCentralizerOfFamily E F) ≤
      Submodule.span ℂ (Set.range fun t => gradingOperator (H t) (hH t))) :
    ∃ t, g2_hodgeGroup (H t) (hH t) b = pelGenericGroup
      (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ b)
        (Algebra.TensorProduct.basis ℂ b) (E.baseChange ℂ))
      (Set.range fun i => LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ b)
        (Algebra.TensorProduct.basis ℂ b) ((F i).baseChange ℂ)) :=
  PELAnalyticFamilySelectionProofs.exists_hodgeGroup_eq_pelGenericGroup_aux
    b E F H hH hAn hE hF hSpan

example {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n k : ℕ}
    (b : Module.Basis (Fin n) ℚ V) (E : LinearMap.BilinForm ℚ V) (F : Fin k → Module.End ℚ V)
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (hH : DirectSum.IsInternal H)
    (hE : ∀ p q r s : ℤ, ∀ x ∈ H (p, q), ∀ y ∈ H (r, s),
      p - q + (r - s) ≠ 0 → E.baseChange ℂ x y = 0)
    (hF : ∀ i pq x, x ∈ H pq → (F i).baseChange ℂ x ∈ H pq)
    (hSpan : complexSpan (skewCentralizerOfFamily E F) ≤ ℂ ∙ gradingOperator H hH) :
    g2_hodgeGroup H hH b = pelGenericGroup
      (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ b)
        (Algebra.TensorProduct.basis ℂ b) (E.baseChange ℂ))
      (Set.range fun i => LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ b)
        (Algebra.TensorProduct.basis ℂ b) ((F i).baseChange ℂ)) := by
  obtain ⟨_, h⟩ := exists_hodgeGroup_eq_pelGenericGroup (m := 0) b E F (fun _ => H)
    (fun _ => hH) (fun _ _ _ => analyticOnNhd_const) (fun _ => hE) (fun _ => hF)
    (by rwa [Set.range_const])
  exact h

#print axioms exists_hodgeGroup_eq_pelGenericGroup

end HodgeLean.Foundations.Program.GeneralTypeIII
