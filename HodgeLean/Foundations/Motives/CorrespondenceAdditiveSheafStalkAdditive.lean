module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafStalkFunctor

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Stalks preserve addition of additive sheaf morphisms. -/
instance additiveSheafStalkFunctor_additive (Y : TopCat.{0}) (x : Y) :
    (additiveSheafStalkFunctor Y x).Additive := by
  unfold additiveSheafStalkFunctor
  infer_instance

end HodgeLean.Foundations.Motives
