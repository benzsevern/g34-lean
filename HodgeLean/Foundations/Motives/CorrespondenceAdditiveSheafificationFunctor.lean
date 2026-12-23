module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

/-! # Actual sheafification with explicit topological categories
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The existing additive sheafification functor with its topological source and target explicit. -/
def additiveSheafificationFunctor (Y : TopCat.{0}) :
    TopCat.Presheaf AddCommGrpCat Y ⥤ TopCat.Sheaf AddCommGrpCat Y :=
  presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat

/-- The actual sheafification functor between topological categories is additive. -/
instance additiveSheafificationFunctor_additive (Y : TopCat.{0}) :
    (additiveSheafificationFunctor Y).Additive where
  map_add {_ _} f g :=
    (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).map_add (f := f) (g := g)

/-- Sheafification is additive when the site is given by a type and its topology. -/
instance additiveSheafificationFunctor_of_additive (M : Type) [TopologicalSpace M] :
    (additiveSheafificationFunctor (TopCat.of M)).Additive :=
  additiveSheafificationFunctor_additive (TopCat.of M)

/-- The additive sheafification functor preserves zero morphisms. -/
instance additiveSheafificationFunctor_preservesZeroMorphisms (Y : TopCat.{0}) :
    (additiveSheafificationFunctor Y).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

/-- Sheafification preserves zero when the site is given by a type and its topology.
The explicit `TopCat.of` head lets instance search match the reduced topology
indices of the sheaf category. -/
instance additiveSheafificationFunctor_of_preservesZeroMorphisms
    (M : Type) [TopologicalSpace M] :
    (additiveSheafificationFunctor (TopCat.of M)).PreservesZeroMorphisms :=
  additiveSheafificationFunctor_preservesZeroMorphisms (TopCat.of M)

end HodgeLean.Foundations.Motives
