module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegerModuleFunctor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Canonical integer modules preserve addition of morphisms. -/
instance additiveIntegerModuleFunctor_additive : additiveIntegerModuleFunctor.Additive where
  map_add := rfl

end HodgeLean.Foundations.Motives
