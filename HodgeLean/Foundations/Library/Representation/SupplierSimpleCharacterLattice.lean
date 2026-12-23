module

public import HodgeLean.Foundations.Library.Representation.SupplierComplementCharacters
public import HodgeLean.Foundations.Library.Representation.SupplierVirtualCharacterRing

/-! Integer generation by actual simple representation characters. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- The integer span of the characters of actual simple finite-dimensional representations.
Source: Serre, Linear Representations of Finite Groups, §2.3 and §9.1. -/
def supplierSimpleCharacterLattice (k G : Type*) [Field k] [Monoid G] : Submodule ℤ (G → k) :=
  Submodule.span ℤ {f | ∃ V : FDRep k G, Simple V ∧ f = V.character}

/-- In characteristic zero every finite group character is an integer combination of actual
 simple representation characters.
Source: Serre, Linear Representations of Finite Groups, §1.4 and §2.3. -/
theorem supplier_character_mem_simple_lattice {k G : Type*} [Field k] [CharZero k]
    [Group G] [Finite G] (V : FDRep k G) :
    V.character ∈ supplierSimpleCharacterLattice k G := by
  classical
  generalize hdim : Module.finrank k V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    cases subsingleton_or_nontrivial V with
    | inl hV =>
      let _ : Subsingleton V := hV
      have hz : V.character = 0 := by
        funext g
        change LinearMap.trace k V (V.ρ g) = 0
        rw [show V.ρ g = 0 from Subsingleton.elim _ _, map_zero]
      rw [hz]
      exact Submodule.zero_mem _
    | inr hV =>
      let _ : Nontrivial V := hV
      let _ : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
      obtain ⟨S, hs, hnS⟩ := supplier_exists_simple_constituent V
      obtain ⟨T, hc⟩ := exists_isCompl S
      have hcm : IsCompl S.toSubmodule T.toSubmodule := by
        refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
        · exact congrArg Subrepresentation.toSubmodule hc.inf_eq_bot
        · exact congrArg Subrepresentation.toSubmodule hc.sup_eq_top
      have hnT : T.toSubmodule ≠ ⊤ := by
        intro he
        have hdis := hcm.disjoint.eq_bot
        rw [he, inf_top_eq] at hdis
        exact hnS hdis
      have hlt := Submodule.finrank_lt hnT
      have hT := ih (Module.finrank k T.toSubmodule) (by simpa only [← hdim] using hlt)
        (FDRep.of T.toRepresentation) rfl
      have hS : (FDRep.of S.toRepresentation).character ∈ supplierSimpleCharacterLattice k G :=
        Submodule.subset_span ⟨_, hs, rfl⟩
      have he : V.character = (FDRep.of S.toRepresentation).character +
          (FDRep.of T.toRepresentation).character :=
        funext (supplier_complement_characters V S T hcm)
      rw [he]
      exact Submodule.add_mem _ hS hT

/-- The virtual-character ring and the integer span of simple characters have exactly the
 same underlying integer lattice.
Source: Serre, Linear Representations of Finite Groups, §9.1. -/
theorem supplier_virtual_character_lattice_eq_simple {k G : Type*} [Field k] [CharZero k]
    [Group G] [Finite G] :
    (supplierVirtualCharacterRing k G).toAddSubgroup.toIntSubmodule =
      supplierSimpleCharacterLattice k G := by
  change Submodule.span ℤ (Set.range (FDRep.character (k := k) (G := G))) = _
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨V, rfl⟩
    exact supplier_character_mem_simple_lattice V
  · apply Submodule.span_le.mpr
    rintro _ ⟨V, _, rfl⟩
    exact Submodule.subset_span ⟨V, rfl⟩

end HodgeLean.Foundations.Program.G34Native
