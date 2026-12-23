module

public import HodgeLean.Foundations.Library.Representation.SupplierSimpleSubrepresentations

/-! From irreducible underlying actions to simple finite-dimensional representation objects. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory
open scoped MonoidAlgebra

/-- An irreducible action gives a simple finite-dimensional representation object.
Source: Mathlib, Representation.irreducible_iff_isSimpleModule_asModule;
Rep.equivalenceModuleMonoidAlgebra; simple_iff_isSimpleModule'. -/
theorem supplier_simple_of_irreducible {k G : Type*} [Field k] [Monoid G]
    (V : FDRep k G) (h : Representation.IsIrreducible V.ρ) : Simple V := by
  let F := forget₂ (FDRep k G) (Rep k G)
  let E := Rep.equivalenceModuleMonoidAlgebra (k := k) (G := G)
  have hM : IsSimpleModule k[G] (Representation.asModule V.ρ) :=
    (Representation.irreducible_iff_isSimpleModule_asModule V.ρ).mp h
  let _ : Simple (E.functor.obj (F.obj V)) := by
    apply (simple_iff_isSimpleModule' _).mpr
    exact hM
  let _ : Simple (F.obj V) := Functor.simple_of_simple_obj E.functor _
  exact Functor.simple_of_simple_obj F V

end HodgeLean.Foundations.Program.G34Native
