module

public import HodgeLean.Foundations.Library.Representation.SupplierSimpleCharacterIndependence
public import HodgeLean.Foundations.RepFoundationsPairing
public import HodgeLean.Foundations.Program.G34Native.ConjugateCharacter

@[expose] public section

/-! # Finite character indices for all complex simple representations -/
noncomputable section
open CategoryTheory HodgeLean.Adapters
namespace HodgeLean.Foundations
open Program Program.G34Native
variable (G : Type) [Group G] [Fintype G]

/-- Simple characters indexed by their actual functions, without repeated isomorphic copies.
Source: Serre, Linear Representations of Finite Groups, §2.3. -/
abbrev SimpleCharacterIndex :=
  {f : G → ℂ // ∃ V : FDRep ℂ G, Simple V ∧ f = V.character}

instance : Finite (SimpleCharacterIndex G) := supplier_simple_characters_independent.finite
instance : Fintype (SimpleCharacterIndex G) := Fintype.ofFinite _

/-- A representative with the specified character.
Source: the witness in `SimpleCharacterIndex`. -/
def simpleCharacterRep (i : SimpleCharacterIndex G) : FDRep ℂ G := i.property.choose

instance (i : SimpleCharacterIndex G) : Simple (simpleCharacterRep G i) :=
  i.property.choose_spec.1

/-- The chosen representative retains the character function literally.
Source: the witness in `SimpleCharacterIndex`. -/
theorem simpleCharacterRep_character (i : SimpleCharacterIndex G) :
    (simpleCharacterRep G i).character = i.val := i.property.choose_spec.2.symm

/-- Equal simple characters determine an isomorphism.
Source: Serre, §2.3, character orthogonality; Mathlib `FDRep.char_orthonormal`. -/
theorem simple_iso_of_character_eq (V W : FDRep ℂ G) [Simple V] [Simple W]
    (h : V.character = W.character) : Nonempty (V ≅ W) := by
  classical
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have he := FDRep.char_orthonormal V W
  have hs := FDRep.char_orthonormal W W
  rw [h] at he
  rw [if_pos (show Nonempty (W ≅ W) from ⟨Iso.refl W⟩)] at hs
  rw [hs] at he
  by_contra hn
  rw [if_neg hn] at he
  exact one_ne_zero he

/-- The finite list contains each simple representation once up to isomorphism.
Source: Serre, §2.3, character orthogonality. -/
theorem simpleCharacterRep_iso_iff (i j : SimpleCharacterIndex G) :
    Nonempty (simpleCharacterRep G i ≅ simpleCharacterRep G j) ↔ i = j := by
  constructor
  · rintro ⟨e⟩
    apply Subtype.ext
    simpa only [simpleCharacterRep_character] using FDRep.char_iso e
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- Every simple representation occurs in the finite character list.
Source: Serre, §2.3, character orthogonality. -/
theorem simpleCharacterRep_covers (V : FDRep ℂ G) (hV : Simple V) :
    ∃ i, Nonempty (V ≅ simpleCharacterRep G i) := by
  letI := hV
  exact ⟨⟨V.character, V, hV, rfl⟩,
    simple_iso_of_character_eq G V _ (simpleCharacterRep_character G ⟨V.character, V, hV, rfl⟩).symm⟩

/-- Conjugation acts on the original simple character functions.
Source: Serre, §§2.3, 6; `conjugateRepresentation_trace`. -/
def simpleCharacterConjugate (i : SimpleCharacterIndex G) : SimpleCharacterIndex G :=
  ⟨fun g => star (i.val g), FDRep.of (HurwitzPrymRex_barRep (simpleCharacterRep G i).ρ),
    rfd_simple_conj _ _ inferInstance (conjugateRepresentation_trace _),
    funext fun g =>
      (congrArg star (congrFun (simpleCharacterRep_character G i).symm g)).trans
        (conjugateRepresentation_trace (simpleCharacterRep G i).ρ g).symm⟩

/-- Conjugation retains both partners of every simple character.
Source: complex conjugation is involutive; Serre, §6. -/
theorem simpleCharacterConjugate_involutive : Function.Involutive (simpleCharacterConjugate G) := by
  intro i
  apply Subtype.ext
  funext g
  exact star_star _

#print axioms simple_iso_of_character_eq
#print axioms simpleCharacterRep_iso_iff
#print axioms simpleCharacterRep_covers
#print axioms simpleCharacterConjugate_involutive
end HodgeLean.Foundations
