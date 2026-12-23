module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

/-! # Finite slice representatives retain their original fibre cardinality
-/
noncomputable section
namespace HodgeLean.Foundations.Motives

/-- A finite slice supported at its zero parameter has the cardinality of
its original marked fibre, with no choice of replacement points.
Source: Fulton, Intersection Theory, §1.4, finite fibres. -/
theorem finite_slice_fibre_cardinality
    {A D Z : Type*} (d : D) (F : A × D → Z) (T : Set Z)
    (S : Finset (A × D))
    (hzero : ∀ z ∈ S, z.2 = d)
    (hF : ∀ z, F z ∈ T ↔ z ∈ S) :
    S.card = Nat.card {a : A | F (a, d) ∈ T} := by
  let E : S ≃ {a : A | F (a, d) ∈ T} :=
    { toFun := fun z => ⟨z.1.1, by
        have hz := (hF z.1).mpr z.2
        change F (z.1.1, d) ∈ T
        rw [← hzero z.1 z.2]
        exact hz⟩
      invFun := fun a => ⟨(a.1, d), (hF _).mp a.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        exact Prod.ext rfl (hzero z.1 z.2).symm
      right_inv := fun a => Subtype.ext rfl }
  have hc : Nat.card S = S.card := by simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hc.symm.trans (Nat.card_congr E)

-- The zero mutation loses the nonzero finite fibre.
example : ¬ (0 : ℕ) = Nat.card {a : Fin 3 | (a, ()) ∈
    ({_z : Fin 3 × Unit | True} : Set (Fin 3 × Unit))} := by
  simp [Nat.card_eq_fintype_card]

example : ({(0, ()) , (1, ())} : Finset (Fin 3 × Unit)).card =
    Nat.card {a : Fin 3 | (a, ()) ∈ ({(0, ()), (1, ())} : Finset (Fin 3 × Unit))} := by
  apply finite_slice_fibre_cardinality () id _ _
  · intro z hz
    exact Subsingleton.elim _ _
  · intro z
    rfl

-- Without the zero-parameter hypothesis two slice points have a one-point fibre.
example : ({((), (0 : Fin 2)), ((), (1 : Fin 2))} : Finset (Unit × Fin 2)).card ≠
    Nat.card {a : Unit | id (a, (0 : Fin 2)) ∈ (Set.univ : Set (Unit × Fin 2))} := by
  simp [Nat.card_eq_fintype_card]

end HodgeLean.Foundations.Motives
