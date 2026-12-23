module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafificationAdditive
public import Mathlib.Algebra.Homology.Functor

@[expose] public section

/-! # Actual sheafification on natural cochain complexes
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The existing sheafification functor acts on natural cochain complexes and their actual maps. -/
def additiveSheafificationComplexFunctor (Y : TopCat.{0}) :
    CochainComplex (TopCat.Presheaf AddCommGrpCat Y) ℕ ⥤
      CochainComplex (TopCat.Sheaf AddCommGrpCat Y) ℕ :=
  (additiveSheafificationFunctor Y).mapHomologicalComplex (ComplexShape.up ℕ)

end HodgeLean.Foundations.Motives
