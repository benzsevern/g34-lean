module

public import HodgeLean.Foundations.Library.Representation.SupplierAtomicSubrepresentation
public import Mathlib.RepresentationTheory.Maschke

/-! Actual simple constituents supplied by Maschke's theorem. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory
open scoped MonoidAlgebra

/-- A nonzero finite group representation in characteristic zero has an actual simple
 subrepresentation, with its literal nonzero underlying subspace retained.
Source: Serre, Linear Representations of Finite Groups, §1.4, Maschke's theorem;
Mathlib, IsSemisimpleModule.exists_simple_submodule. -/
theorem supplier_exists_simple_constituent {k G : Type*} [Field k] [CharZero k]
    [Group G] [Finite G] (V : FDRep k G) [Nontrivial V] :
    ∃ S : Subrepresentation V.ρ, Simple (FDRep.of S.toRepresentation) ∧ S.toSubmodule ≠ ⊥ := by
  let _ : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let _ : Nontrivial (Representation.asModule V.ρ) := (Representation.asModuleEquiv V.ρ).toEquiv.nontrivial
  obtain ⟨N, hN⟩ := IsSemisimpleModule.exists_simple_submodule k[G] (Representation.asModule V.ρ)
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := V.ρ)
  let S := e.symm N
  have hS : IsAtom S := (e.symm.isAtom_iff N).mpr (isSimpleModule_iff_isAtom.mp hN)
  refine ⟨S, supplier_simple_of_atomic_subrepresentation V S hS, ?_⟩
  intro he
  exact hS.ne_bot (Subrepresentation.toSubmodule_injective he)

end HodgeLean.Foundations.Program.G34Native
