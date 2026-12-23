module

public import HodgeConjecture.Mathlib.CategoryTheory.ZeroMorphismsCompat
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafStalkAdditive
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.Exact

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual additive sheaf stalk functor preserves homology. -/
instance additiveSheafStalkFunctor_preservesHomology (Y : TopCat.{0}) (x : Y) :
    (additiveSheafStalkFunctor Y x).PreservesHomology := by
  unfold additiveSheafStalkFunctor
  with_unfolding_all
    exact Functor.preservesHomology_of_preservesMonos_and_cokernels
      (TopCat.Sheaf.forget AddCommGrpCat Y ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat x)

end HodgeLean.Foundations.Motives
