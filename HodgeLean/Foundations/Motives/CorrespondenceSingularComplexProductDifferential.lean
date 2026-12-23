module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularComplexProductSummand
public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafCupDifferential
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafInclusionDifferential

@[expose] public section

/-! # Actual singular multiplication respects the total tensor differential
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The total singular multiplication components commute with the actual differential. -/
theorem singularCochainComplexProductComponent_differential (R : Type) [CommRing R] (Y : TopCat.{0})
    (n : ℕ) :
    (additiveTensorPresheafComplex Y (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y)
        (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y)).d n (n + 1) ≫
      singularCochainComplexProductComponent R Y (n + 1) =
    singularCochainComplexProductComponent R Y n ≫
      (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y).d n (n + 1) := by
  letI := additiveTensorPresheafBifunctor_preservesZero (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_preservesZero (Opens Y)
  let K := AlgebraicTopology.Singular.singularCochainPresheafComplex R Y
  apply HomologicalComplex.mapBifunctor.hom_ext
    (K₁ := K) (K₂ := K) (F := additiveTensorPresheafBifunctor (Opens Y)) (c := ComplexShape.up ℕ)
  intro p q h
  have hpq : p + q = n := h
  subst n
  change additiveTensorPresheafComplexInclusion Y K K p q (p + q) rfl ≫
      ((additiveTensorPresheafComplex Y K K).d (p + q) (p + q + 1) ≫
        singularCochainComplexProductComponent R Y (p + q + 1)) =
    additiveTensorPresheafComplexInclusion Y K K p q (p + q) rfl ≫
      (singularCochainComplexProductComponent R Y (p + q) ≫ K.d (p + q) (p + q + 1))
  rw [← Category.assoc, additiveTensorPresheafComplexInclusion_differential,
    Preadditive.add_comp, Linear.units_smul_comp]
  simp only [Category.assoc]
  rw [singularCochainComplexProductComponent_summand R Y (p + 1) q (p + q + 1) (by omega),
    singularCochainComplexProductComponent_summand R Y p (q + 1) (p + q + 1) (by omega)]
  conv_rhs => rw [← Category.assoc, singularCochainComplexProductComponent_summand]
  simp only [K, AlgebraicTopology.Singular.singularCochainPresheafComplex_d]
  exact (add_comm _ _).trans (singularCochainPresheafProductOf_differential R Y p q).symm

end HodgeLean.Foundations.Motives
