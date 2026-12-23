/-
Licensed under Apache-2.0; see HodgeLean/Ported/Stacks/LICENSE.
Source: https://github.com/AxiomMath/Stacks, commit c496df0d9beea9deaeabcea8492605f9a0a2313b, file StacksFrontier/CategoryTheory/Triangulated/ZeroRetract.lean.
Modified: module path moved under HodgeLean.Ported.Stacks; no other change.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Retract

/-!
# Retracts of zero objects

A retract of a zero object is a zero object. The statement needs no zero morphisms: the
retraction data already exhibit an isomorphism once the two morphisms out of the zero
object are identified.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Limits

/-- A retract of a zero object is a zero object. -/
lemma IsZero.of_retract {C : Type u} [Category.{v} C] {X Y : C} (hX : IsZero X)
    (r : Retract Y X) : IsZero Y :=
  hX.of_iso ⟨r.i, r.r, r.retract, hX.eq_of_src _ _⟩

end CategoryTheory.Limits
