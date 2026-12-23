module

public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! # Orienting every pair of a finite involution -/
noncomputable section
namespace HodgeLean.Foundations
variable {A : Type} [Fintype A] (c : A → A) (hc : Function.Involutive c)
  (s : A) (hs : c s ≠ s)

/-- Choose one member of each nontrivial pair, orienting the specified pair toward s.
Source: the decomposition of a finite involution into fixed points and disjoint pairs. -/
abbrev InvolutionPairIndex :=
  {a : A // c a ≠ a ∧ (a = s ∨ (c a ≠ s ∧ Fintype.equivFin A a < Fintype.equivFin A (c a)))}

include hc

/-- Exactly one member of each nontrivial pair is selected.
Source: trichotomy in the finite enumeration and involutivity. -/
theorem involutionPairIndex_or (a : A) (ha : c a ≠ a) :
    (a = s ∨ (c a ≠ s ∧ Fintype.equivFin A a < Fintype.equivFin A (c a))) ∨
    (c a = s ∨ (c (c a) ≠ s ∧ Fintype.equivFin A (c a) < Fintype.equivFin A (c (c a)))) := by
  classical
  by_cases h : a = s
  · exact Or.inl (Or.inl h)
  by_cases h' : c a = s
  · exact Or.inr (Or.inl h')
  rcases lt_or_gt_of_ne (fun he => ha ((Fintype.equivFin A).injective he.symm)) with hl | hr
  · exact Or.inl (Or.inr ⟨h', hl⟩)
  · exact Or.inr (Or.inr ⟨by rwa [hc a], by rwa [hc a]⟩)

/-- Distinct selected pairs never have opposite selected members.
Source: asymmetry of the ordering of the pair members. -/
theorem involutionPairIndex_not_opposite (i j : InvolutionPairIndex c s) :
    i.val ≠ c j.val := by
  classical
  intro he
  have hj : c i.val = j.val := by rw [he, hc j.val]
  rcases i.property.2 with hi | hi
  · rcases j.property.2 with hj' | hj'
    · exact j.property.1 (he.symm.trans (hi.trans hj'.symm))
    · exact hj'.1 (he.symm.trans hi)
  · rcases j.property.2 with hj' | hj'
    · exact hi.1 (hj.trans hj')
    · rw [he, hc j.val] at hi
      exact (not_lt_of_gt hj'.2) hi.2

/-- The specified nonfixed element is one of the selected pair representatives.
Source: the orientation in `InvolutionPairIndex`. -/
def involutionSelectedPair : InvolutionPairIndex c s := ⟨s, hs, Or.inl rfl⟩

/-- Every element is a fixed point or belongs to one selected pair in one orientation.
Source: the partition of a finite involution into its orbits. -/
theorem involutionPairIndex_covers (a : A) :
    c a = a ∨ (∃ i : InvolutionPairIndex c s, a = i.val) ∨
      (∃ i : InvolutionPairIndex c s, a = c i.val) := by
  classical
  by_cases ha : c a = a
  · exact Or.inl ha
  rcases involutionPairIndex_or c hc s a ha with hp | hp
  · exact Or.inr (Or.inl ⟨⟨a, ha, hp⟩, rfl⟩)
  · exact Or.inr (Or.inr ⟨⟨c a, by simpa only [hc a] using Ne.symm ha, hp⟩, (hc a).symm⟩)

#print axioms involutionPairIndex_or
#print axioms involutionPairIndex_not_opposite
#print axioms involutionPairIndex_covers
end HodgeLean.Foundations
