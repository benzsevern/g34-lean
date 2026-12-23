module

public import HodgeLean.Foundations.Library.Representation.OccurringSubgroupRetraction
public import HodgeLean.Foundations.Library.Representation.InvolutionPartition
public import HodgeLean.Foundations.Library.Representation.SupplierSigmaCoordinate

@[expose] public section

/-! # The entire occurring integral and mod-two character lattice -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory HodgeLean.Papers
namespace HodgeLean.Foundations
open Program.G34Native
attribute [local instance] Classical.decEq
variable {G V : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
  (hω : ω.Nondegenerate) (hωG : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
  (s : OccurringCharacterIndex ρ)

/-- All occurring nonreal pairs in one orientation, with s as the selected representative.
Source: G34 v1.5, §4.2; Serre, Linear Representations of Finite Groups, §2.6. -/
abbrev OccurringNonrealIndex := InvolutionPairIndex (occurringCharacterConjugate ρ ω hω hωG) s

/-- The first member of each occurring nonreal pair.
Source: G34 v1.5, §4.2. -/
def occurringPairRep (i : OccurringNonrealIndex ρ ω hω hωG s) : FDRep ℂ G :=
  simpleCharacterRep G i.val.val

/-- The conjugate member on the same ambient space.
Source: G34 v1.5, §4.2. -/
def occurringPairConjugateRep (i : OccurringNonrealIndex ρ ω hω hωG s) : FDRep ℂ G :=
  simpleCharacterRep G (occurringCharacterConjugate ρ ω hω hωG i.val).val

/-- Every occurring quaternionic simple representation gives a mod-two coordinate.
Source: G34 v1.5, §4.2; Serre, §13.2. -/
def occurringQuaternionicRep (i : OccurringQuaternionicIndex ρ) : FDRep ℂ G :=
  simpleCharacterRep G i.val.val

variable (hs : occurringCharacterConjugate ρ ω hω hωG s ≠ s)

/-- The selected simple constituent is exactly the selected integral basis coordinate,
and every quaternionic coordinate of it is zero.
Source: Serre, §2.3, Schur orthogonality; G34 v1.5, Theorem 5.1. -/
theorem occurringBrauer_sigma_coordinate :
    supplierIntegralCharacter (occurringPairRep ρ ω hω hωG s)
      (occurringPairConjugateRep ρ ω hω hωG s) (occurringQuaternionicRep ρ)
      (simpleCharacterRep G s.val) =
      (Pi.single (⟨s, hs, Or.inl rfl⟩ : OccurringNonrealIndex ρ ω hω hωG s) 1, 0) := by
  refine supplier_sigma_coordinate (occurringPairRep ρ ω hω hωG s)
    (occurringPairConjugateRep ρ ω hω hωG s) (occurringQuaternionicRep ρ)
    (simpleCharacterRep G s.val) ⟨s, hs, Or.inl rfl⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · infer_instance
  · intro i; exact inferInstanceAs (Simple (simpleCharacterRep G i.val.val))
  · intro i; exact inferInstanceAs (Simple (simpleCharacterRep G
      (occurringCharacterConjugate ρ ω hω hωG i.val).val))
  · intro i; exact inferInstanceAs (Simple (simpleCharacterRep G i.val.val))
  · intro i
    rw [show occurringPairRep ρ ω hω hωG s i = simpleCharacterRep G i.val.val from rfl,
      simpleCharacterRep_iso_iff]
    constructor
    · intro he
      exact Subtype.ext (Subtype.ext he)
    · intro he
      exact congrArg (fun j : OccurringNonrealIndex ρ ω hω hωG s => j.val.val) he
  · intro i
    refine ⟨fun e => ?_⟩
    have he := (simpleCharacterRep_iso_iff G _ _).mp ⟨e⟩
    have ho : occurringCharacterConjugate ρ ω hω hωG i.val = s := Subtype.ext he
    exact involutionPairIndex_not_opposite (occurringCharacterConjugate ρ ω hω hωG)
      (occurringCharacterConjugate_involutive ρ ω hω hωG) s
      ⟨s, hs, Or.inl rfl⟩ i ho.symm
  · intro i
    refine ⟨fun e => ?_⟩
    have he := (simpleCharacterRep_iso_iff G _ _).mp ⟨e⟩
    apply hs
    apply Subtype.ext
    change simpleCharacterConjugate G s.val = s.val
    rw [← he]
    apply (simpleCharacterConjugate_fixed_iff G i.val.val).mpr
    rw [i.property]
    norm_num

#print axioms occurringBrauer_sigma_coordinate
end HodgeLean.Foundations
