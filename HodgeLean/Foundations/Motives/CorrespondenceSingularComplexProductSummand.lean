module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularComplexProductComponent

@[expose] public section

/-! # Evaluation of actual singular total multiplication on summands
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Restriction of total singular multiplication to one summand is its actual indexed cochain product. -/
@[reassoc]
theorem singularCochainComplexProductComponent_summand (R : Type) [CommRing R] (Y : TopCat.{0})
    (p q n : ℕ) (h : p + q = n) :
    additiveTensorPresheafComplexInclusion Y
        (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y)
        (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y) p q n h ≫
      singularCochainComplexProductComponent R Y n = singularCochainPresheafProductOf R Y h := by
  letI := additiveTensorPresheafBifunctor_preservesZero (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_preservesZero (Opens Y)
  exact HomologicalComplex.ι_mapBifunctorDesc
    (K₁ := AlgebraicTopology.Singular.singularCochainPresheafComplex R Y)
    (K₂ := AlgebraicTopology.Singular.singularCochainPresheafComplex R Y)
    (F := additiveTensorPresheafBifunctor (Opens Y)) (c := ComplexShape.up ℕ) (j := n)
    (fun p q h => singularCochainPresheafProductOf R Y h) p q h

end HodgeLean.Foundations.Motives
