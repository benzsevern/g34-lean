module

public import HodgeLean.Foundations.Library.Representation.SupplierIrreducibleSimple

/-! Simple representations carried by atoms in an invariant-subspace lattice. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- An atom of the subrepresentation lattice carries an actual simple finite-dimensional
 representation.
Source: Serre, Linear Representations of Finite Groups, §1.3, irreducible subrepresentations. -/
theorem supplier_simple_of_atomic_subrepresentation {k G : Type*} [Field k] [Monoid G]
    (V : FDRep k G) (S : Subrepresentation V.ρ) (hS : IsAtom S) :
    Simple (FDRep.of S.toRepresentation) := by
  apply supplier_simple_of_irreducible
  change Representation.IsIrreducible S.toRepresentation
  have hn : S.toSubmodule ≠ ⊥ := by
    intro h
    apply hS.ne_bot
    exact Subrepresentation.toSubmodule_injective h
  let _ : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hn
  have hbt : (⊥ : Subrepresentation S.toRepresentation) ≠ ⊤ := by
    intro h
    have he : (⊥ : Submodule k S.toSubmodule) = ⊤ :=
      congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top he
  let _ : Nontrivial (Subrepresentation S.toRepresentation) := nontrivial_of_ne _ _ hbt
  apply IsSimpleOrder.of_forall_eq_top
  intro T hT
  have hnT : T.toSubmodule ≠ ⊥ := by
    intro h
    exact hT (Subrepresentation.toSubmodule_injective h)
  let U : Subrepresentation V.ρ :=
    { toSubmodule := T.toSubmodule.map S.toSubmodule.subtype
      apply_mem_toSubmodule := by
        rintro g _ ⟨w, hw, rfl⟩
        exact ⟨S.toRepresentation g w, T.apply_mem_toSubmodule g hw, rfl⟩ }
  have hUS : U ≤ S := by
    rintro _ ⟨w, _, rfl⟩
    exact w.property
  have hUn : U ≠ ⊥ := by
    obtain ⟨w, hw, hwn⟩ := T.toSubmodule.ne_bot_iff.mp hnT
    intro he
    have hm : (w : V) ∈ U := ⟨w, hw, rfl⟩
    rw [he] at hm
    exact hwn (Subtype.ext ((Submodule.mem_bot k).mp hm))
  have heq : U = S := le_antisymm hUS ((isAtom_iff_le_of_ge.mp hS).2 U hUn hUS)
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.eq_top_iff'.mpr
  intro w
  have hm : (w : V) ∈ U := by rw [heq]; exact w.property
  obtain ⟨u, hu, hue⟩ := hm
  have huw : u = w := Subtype.ext hue
  exact huw ▸ hu

end HodgeLean.Foundations.Program.G34Native
