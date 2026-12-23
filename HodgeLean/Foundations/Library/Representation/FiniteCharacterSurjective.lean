module

public import HodgeLean.Foundations.Library.Representation.FiniteCharacterMarking
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! # A character of order n supplies all standard cyclic coordinates -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations
variable {H : Type*} [Group H]

/-- The standard marking is onto the full cyclic group at the character's actual order.
In particular its coordinate group cannot be replaced by a proper subgroup.
Source: Serre, Linear Representations of Finite Groups, §1.1; Lagrange's theorem. -/
theorem finiteCharacterMarking_surjective (χ : H →* ℂˣ) [NeZero (orderOf χ)] :
    Function.Surjective (finiteCharacterMarking χ) := by
  classical
  let f := finiteCharacterMarking χ
  let R := f.range
  have hp : χ ^ Nat.card R = 1 := by
    apply MonoidHom.ext
    intro h
    change χ h ^ Nat.card R = 1
    have hm : f h ^ Nat.card R = 1 :=
      congrArg (fun z : R => z.val)
        (pow_card_eq_one' (x := (⟨f h, ⟨h, rfl⟩⟩ : R)))
    have he : standardRootsCoordinates (orderOf χ) (f h) = characterIntoRoots χ h :=
      (standardRootsCoordinates (orderOf χ)).apply_symm_apply _
    have hh := congrArg (standardRootsCoordinates (orderOf χ)) hm
    rw [map_pow, map_one, he] at hh
    exact congrArg (fun z : rootsOfUnity (orderOf χ) ℂ => (z : ℂˣ)) hh
  have hdiv : orderOf χ ∣ Nat.card R := orderOf_dvd_of_pow_eq_one hp
  have hpos : 0 < Nat.card R := Nat.card_pos
  have hcard : Nat.card (Multiplicative (ZMod (orderOf χ))) ≤ Nat.card R := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact Nat.le_of_dvd hpos hdiv
  have hs : Function.Surjective (fun z : R => z.val) :=
    (Subtype.val_injective.bijective_of_nat_card_le hcard).surjective
  intro a
  obtain ⟨z, hz⟩ := hs a
  obtain ⟨h, hh⟩ := z.property
  exact ⟨h, hh.trans hz⟩

#print axioms finiteCharacterMarking_surjective
end HodgeLean.Foundations
