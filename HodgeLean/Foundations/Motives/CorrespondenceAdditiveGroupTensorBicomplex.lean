module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveGroupTensorObjAdditive
public import Mathlib.Algebra.Homology.Bifunctor

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- The integer tensor bicomplex of two nonnegative complexes of abelian groups. -/
def additiveGroupTensorBicomplex (K L : CochainComplex AddCommGrpCat.{0} ℕ) :
    HomologicalComplex₂ AddCommGrpCat.{0} (.up ℕ) (.up ℕ) :=
  ((additiveGroupTensorBifunctor.mapBifunctorHomologicalComplex (.up ℕ) (.up ℕ)).obj K).obj L

end HodgeLean.Foundations.Motives
