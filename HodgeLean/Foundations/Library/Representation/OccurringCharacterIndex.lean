module

public import HodgeLean.Foundations.Library.Representation.SimpleCharacterForms
public import HodgeLean.Foundations.Library.Representation.ConjugateOccurrence

@[expose] public section

/-! # Finite character indices in a specified paired representation -/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations
variable {G V : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The simple characters actually occurring in the specified ambient representation.
Source: Serre, Linear Representations of Finite Groups, §2.6. -/
abbrev OccurringCharacterIndex (ρ : Representation ℂ G V) :=
  {i : SimpleCharacterIndex G // 0 < Module.finrank ℂ (rfd_mult (simpleCharacterRep G i) ρ)}

variable (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
  (hω : ω.Nondegenerate) (hωG : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)

/-- Conjugation preserves the finite list of constituents of this very representation.
Source: Serre, §§2.3, 2.6; `conjugateOccurrence_positive`. -/
def occurringCharacterConjugate (i : OccurringCharacterIndex ρ) : OccurringCharacterIndex ρ :=
  ⟨simpleCharacterConjugate G i.val,
    conjugateOccurrence_positive ρ ω hω hωG _ _ inferInstance
      (fun g => by rw [simpleCharacterRep_character, simpleCharacterRep_character]; rfl)
      i.property⟩

/-- Both members of each occurring pair remain in the same ambient space.
Source: Serre, §§2.3, 2.6; involutivity of complex conjugation. -/
theorem occurringCharacterConjugate_involutive :
    Function.Involutive (occurringCharacterConjugate ρ ω hω hωG) := by
  intro i
  apply Subtype.ext
  exact simpleCharacterConjugate_involutive G i.val

/-- Occurring quaternionic constituents, with no omission of the mod-two coordinates.
Source: Serre, §13.2; G34 v1.5, §4.2. -/
abbrev OccurringQuaternionicIndex :=
  {i : OccurringCharacterIndex ρ // rfd_indicator (simpleCharacterRep G i.val) = -1}

/-- Every retained quaternionic constituent has the original form-type input.
Source: Serre, §13.2; `quaternionicInvariantForm`. -/
theorem occurringQuaternionic_form (i : OccurringQuaternionicIndex ρ) :
    ∃ B : LinearMap.BilinForm ℂ (simpleCharacterRep G i.val.val), B.IsAlt ∧ B.Nondegenerate ∧
      ∀ g x y, B ((simpleCharacterRep G i.val.val).ρ g x)
        ((simpleCharacterRep G i.val.val).ρ g y) = B x y :=
  quaternionicInvariantForm _ inferInstance i.property

#print axioms occurringCharacterConjugate
#print axioms occurringCharacterConjugate_involutive
#print axioms occurringQuaternionic_form
end HodgeLean.Foundations
