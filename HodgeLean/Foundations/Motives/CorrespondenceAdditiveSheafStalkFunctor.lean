module

public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- The actual stalk functor on additive sheaves with its topological category explicit. -/
def additiveSheafStalkFunctor (Y : TopCat.{0}) (x : Y) :
    TopCat.Sheaf AddCommGrpCat.{0} Y ⥤ AddCommGrpCat.{0} :=
  TopCat.Sheaf.forget AddCommGrpCat Y ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat x

end HodgeLean.Foundations.Motives
