module

public import Mathlib.Algebra.Group.Defs

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-- The point fibre of the ordered product over the base. The total space
is the sigma type over the base, with a one-point fibre for the empty word.
Source: G34 spread route A, group 3. -/
def WordProductFibre {ι M : Type*} (F : ι → M → Type*) (m : M) : List ι → Type _
  | [] => PUnit
  | i :: w => F i m × WordProductFibre F m w

example {ι M : Type*} (F : ι → M → Type*) (m : M) :
    WordProductFibre F m [] := PUnit.unit

/-- The ordered sum of the component labels in the common fibre.
Source: G34 spread route A, group 3. -/
def wordProductLabel {ι M : Type*} {F : ι → M → Type*} {V : M → Type*}
    [∀ m, AddMonoid (V m)] (label : ∀ i m, F i m → V m) (m : M) :
    (w : List ι) → WordProductFibre F m w → V m
  | [], _ => 0
  | i :: w, x => label i m x.1 + wordProductLabel label m w x.2

example {ι M : Type*} {F : ι → M → Type*} {V : M → Type*}
    [∀ m, AddMonoid (V m)] (label : ∀ i m, F i m → V m) (m : M) :
    wordProductLabel label m [] PUnit.unit = 0 := rfl

end HodgeLean.Foundations.Library.Hilbert
