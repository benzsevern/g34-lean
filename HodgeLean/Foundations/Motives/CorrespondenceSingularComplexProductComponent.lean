module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafCupDegree
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorZero

@[expose] public section

/-! # Degree components of actual singular tensor multiplication
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The existing Alexander--Whitney products assemble over all summands in a total tensor degree. -/
def singularCochainComplexProductComponent (R : Type) [CommRing R] (Y : TopCat.{0}) (n : ℕ) :
    (additiveTensorPresheafComplex Y (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y)
      (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y)).X n ⟶
    (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y).X n := by
  letI := additiveTensorPresheafBifunctor_preservesZero (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_preservesZero (Opens Y)
  exact HomologicalComplex.mapBifunctorDesc (fun p q h => singularCochainPresheafProductOf R Y h)

end HodgeLean.Foundations.Motives
