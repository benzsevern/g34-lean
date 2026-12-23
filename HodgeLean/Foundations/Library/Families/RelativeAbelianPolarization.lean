module

public import HodgeLean.Foundations.Library.Families.RelativeAbelianPolarizationDefs
import HodgeLean.Foundations.Library.Families.RelativeAbelianPolarizationProofs

/-! # Relative cube and square

Implications from the relative abelian scheme and its invertible line to the cube
and square identities over a test scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization

/-- The cube identity pulled back by any three points over a test scheme.
Source: Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties* (2021 revision),
Proposition 3.2.3.1 (checked against source). -/
public theorem relative_cube {S : Scheme.{u}} (A : RelativeAbelianScheme S) (L : A.total.left.Modules)
    (hL : L.IsInvertible) (T : Over S) (a b c : T ⟶ A.total) :
    letI := A.group
    let P (x : T ⟶ A.total) := (Scheme.Modules.pullback x.left).obj L
    Nonempty ((((P ((a * b) * c) ⊗ P a) ⊗ (P b ⊗ P c))) ≅
      ((P (a * b) ⊗ P (a * c)) ⊗ (P (b * c) ⊗ P 1))) :=
  relative_cube_aux A L hL T a b c

/-- The theorem of the square on a test scheme, using local isomorphism over that scheme
to identify translation differences modulo pullbacks from the test base.
Source: Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties* (2021 revision),
Construction 1.3.2.7 and Proposition 3.2.3.1 (checked against source). -/
public theorem relative_square {S : Scheme.{u}} (A : RelativeAbelianScheme S) (L : A.total.left.Modules)
    (hL : L.IsInvertible) (T : Over S) (x y : T ⟶ A.total) :
    letI := A.group
    let E (z : T ⟶ A.total) := (Scheme.Modules.pullback (translateAlong z)).obj L
    let P := (Scheme.Modules.pullback (pullback.fst A.total.hom T.hom)).obj L
    Scheme.Modules.LocallyIsoOver (pullback.snd A.total.hom T.hom) (E (x * y) ⊗ P) (E x ⊗ E y) :=
  relative_square_aux A L hL T x y

#print axioms relative_cube
#print axioms relative_square

end HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization
