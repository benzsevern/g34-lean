module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveStalkFunctorAdditive
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives

/-- The actual stalk functor preserves colimits of small diagrams. -/
instance additivePresheafStalkFunctor_preservesColimits (Y : TopCat.{0}) (x : Y) :
    PreservesColimitsOfSize.{0, 0} (additivePresheafStalkFunctor Y x) :=
  inferInstanceAs (PreservesColimitsOfSize.{0, 0}
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat x))

end HodgeLean.Foundations.Motives
