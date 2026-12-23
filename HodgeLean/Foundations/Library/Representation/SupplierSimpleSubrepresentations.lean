module

public import HodgeLean.Foundations.Library.Representation.SupplierSimpleEndomorphisms

/-! The invariant-subspace consequence of categorical simplicity. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- A nonzero invariant subspace of a simple finite-dimensional representation is the whole space.
Source: Mathlib, CategoryTheory.Simple.mono_isIso_iff_nonzero; FDRep.isoToLinearEquiv. -/
theorem supplier_simple_subrepresentation {k G : Type*} [Field k] [Monoid G]
    (V : FDRep k G) [Simple V] (S : Subrepresentation V.ρ)
    (hS : S.toSubmodule ≠ ⊥) : S.toSubmodule = ⊤ := by
  let W : FDRep k G := FDRep.of S.toRepresentation
  let f : Representation.IntertwiningMap W.ρ V.ρ := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  let inc : W ⟶ V := (supplierFDRepHomIntertwining W V).symm f
  let _ : Mono inc := ConcreteCategory.mono_of_injective inc (by
    change Function.Injective (fun x : S.toSubmodule => (x : V))
    exact Subtype.val_injective)
  have hn : inc ≠ 0 := by
    intro hz
    obtain ⟨v, hvS, hv⟩ := S.toSubmodule.ne_bot_iff.mp hS
    have hf : f = 0 := by
      have h := congrArg (supplierFDRepHomIntertwining W V) hz
      simpa only [inc, LinearEquiv.apply_symm_apply, map_zero] using h
    exact hv (congrArg (fun F : Representation.IntertwiningMap W.ρ V.ρ => F ⟨v, hvS⟩) hf)
  let _ : IsIso inc := isIso_of_mono_of_nonzero hn
  have hsurj := (FDRep.isoToLinearEquiv (asIso inc)).surjective
  change Function.Surjective (fun x : S.toSubmodule => (x : V)) at hsurj
  apply Submodule.eq_top_iff'.mpr
  intro v
  obtain ⟨w, hw⟩ := hsurj v
  exact hw ▸ w.property

/-- A simple finite-dimensional representation has a nonzero underlying vector space.
Source: Mathlib, CategoryTheory.id_nonzero; FDRep.forget₂HomLinearEquiv. -/
theorem supplier_simple_nontrivial {k G : Type*} [Field k] [Monoid G]
    (V : FDRep k G) [Simple V] : Nontrivial V := by
  by_contra h
  let _ : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
  apply CategoryTheory.id_nonzero V
  apply (supplierFDRepHomIntertwining V V).injective
  rw [map_zero]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  exact Subsingleton.elim _ _

end HodgeLean.Foundations.Program.G34Native
