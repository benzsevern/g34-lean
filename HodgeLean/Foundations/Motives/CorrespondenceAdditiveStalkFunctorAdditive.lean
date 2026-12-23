module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveStalkFunctor

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Stalks preserve addition of presheaf morphisms. -/
instance additivePresheafStalkFunctor_additive (Y : TopCat.{0}) (x : Y) :
    (additivePresheafStalkFunctor Y x).Additive :=
  inferInstanceAs (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).Additive

end HodgeLean.Foundations.Motives
