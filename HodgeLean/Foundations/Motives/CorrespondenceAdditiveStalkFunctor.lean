module

public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- The stalk functor with its topological presheaf category explicit. -/
def additivePresheafStalkFunctor (Y : TopCat.{0}) (x : Y) :
    TopCat.Presheaf AddCommGrpCat.{0} Y ⥤ AddCommGrpCat.{0} :=
  TopCat.Presheaf.stalkFunctor AddCommGrpCat x

end HodgeLean.Foundations.Motives
