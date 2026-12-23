module

public import HodgeLean.Foundations.LefschetzOneOne.ModuleTransport
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

@[expose] public section

/-! # Finite algebraic line sums for analytic presentations

The summands retain algebraic module sheaves; relations are actual sheaf morphisms.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.LefschetzOneOne

/-- A finite list of algebraic invertible summands.
Source: Serre, GAGA, §3, no. 17, presentations by sums of negative twists. -/
structure GagaLineSum (X : Scheme) where
  size : ℕ
  line : Fin size → Curves.Picard.LineBundles.Line X

example (X : Scheme) : GagaLineSum X := ⟨1, fun _ ↦ Curves.Picard.LineBundles.trivialLine X⟩

/-- The actual coproduct module of the retained finite list.
Source: Serre, GAGA, §3, no. 17, finite presentations. -/
def GagaLineSum.module {X : Scheme} (P : GagaLineSum X) : X.Modules :=
  ∐ fun i ↦ (P.line i).module

example {X : Scheme} (P : GagaLineSum X) (i : Fin P.size) :
    (P.line i).module ⟶ P.module := Sigma.ι (fun j ↦ (P.line j).module) i

end HodgeLean.Foundations.LefschetzOneOne
