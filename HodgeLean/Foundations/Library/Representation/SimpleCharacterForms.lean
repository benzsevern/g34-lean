module

public import HodgeLean.Foundations.Library.Representation.SimpleCharacterIndex
public import HodgeLean.Foundations.Library.Representation.InvolutionPartition
public import HodgeLean.Foundations.Library.Representation.SimpleInvariantForm

@[expose] public section

/-! # The three form types in the finite simple-character list -/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations
variable (G : Type) [Group G] [Fintype G]

/-- The quaternionic character indices, retaining every such simple representation.
Source: Serre, Linear Representations of Finite Groups, §13.2. -/
abbrev QuaternionicCharacterIndex :=
  {i : SimpleCharacterIndex G // rfd_indicator (simpleCharacterRep G i) = -1}

/-- The orthogonal character indices.
Source: Serre, Linear Representations of Finite Groups, §13.2. -/
abbrev OrthogonalCharacterIndex :=
  {i : SimpleCharacterIndex G // rfd_indicator (simpleCharacterRep G i) = 1}

/-- Nonzero indicator is precisely the fixed-character case of complex conjugation.
Source: Serre, §13.2, Frobenius–Schur theorem; `rfd_indicator_cases`. -/
theorem simpleCharacterConjugate_fixed_iff (i : SimpleCharacterIndex G) :
    simpleCharacterConjugate G i = i ↔ rfd_indicator (simpleCharacterRep G i) ≠ 0 := by
  classical
  have hh := (rfd_indicator_cases (simpleCharacterRep G i) inferInstance).2.1
  have he : simpleCharacterConjugate G i = i ↔
      ∀ g, star ((simpleCharacterRep G i).character g) = (simpleCharacterRep G i).character g := by
    rw [simpleCharacterRep_character]
    constructor
    · intro h g
      exact congrFun (congrArg Subtype.val h) g
    · intro h
      exact Subtype.ext (funext h)
  rw [he]
  exact not_not.symm.trans (not_congr hh).symm

/-- Each quaternionic coordinate keeps its original nondegenerate invariant alternating form.
Source: Serre, §13.2; `quaternionicInvariantForm`. -/
theorem quaternionicCharacter_form (i : QuaternionicCharacterIndex G) :
    ∃ B : LinearMap.BilinForm ℂ (simpleCharacterRep G i.val), B.IsAlt ∧ B.Nondegenerate ∧
      ∀ g x y, B ((simpleCharacterRep G i.val).ρ g x) ((simpleCharacterRep G i.val).ρ g y) = B x y :=
  quaternionicInvariantForm _ inferInstance i.property

/-- Every fixed character belongs to exactly one of the two nonzero indicator types.
Source: Serre, §13.2, Frobenius–Schur trichotomy. -/
theorem simpleCharacter_fixed_types (i : SimpleCharacterIndex G)
    (hi : simpleCharacterConjugate G i = i) :
    rfd_indicator (simpleCharacterRep G i) = -1 ∨ rfd_indicator (simpleCharacterRep G i) = 1 := by
  have hn := (simpleCharacterConjugate_fixed_iff G i).mp hi
  rcases (rfd_indicator_cases (simpleCharacterRep G i) inferInstance).1 with h | h | h
  · exact Or.inr h
  · exact False.elim (hn h)
  · exact Or.inl h

#print axioms simpleCharacterConjugate_fixed_iff
#print axioms quaternionicCharacter_form
#print axioms simpleCharacter_fixed_types
end HodgeLean.Foundations
