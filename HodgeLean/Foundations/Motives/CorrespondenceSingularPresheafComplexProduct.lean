module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularComplexProductDifferential

@[expose] public section

/-! # Actual Alexander--Whitney multiplication as a map of presheaf complexes
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual Alexander--Whitney products give a chain map out of the actual total singular tensor complex. -/
def singularCochainPresheafComplexProduct (R : Type) [CommRing R] (Y : TopCat.{0}) :
    additiveTensorPresheafComplex Y (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y)
      (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y) ⟶
    AlgebraicTopology.Singular.singularCochainPresheafComplex R Y where
  f n := singularCochainComplexProductComponent R Y n
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst j
    exact (singularCochainComplexProductComponent_differential R Y i).symm

end HodgeLean.Foundations.Motives
