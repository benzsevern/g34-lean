module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexInclusion

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The differential of an actual tensor summand is the sum of the two signed input differentials. -/
theorem additiveTensorPresheafComplexInclusion_differential (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ) :
    additiveTensorPresheafComplexInclusion Y K L p q (p + q) rfl ≫
      (additiveTensorPresheafComplex Y K L).d (p + q) (p + q + 1) =
    additiveTensorPresheafMap (K.d p (p + 1)) (𝟙 (L.X q)) ≫
      additiveTensorPresheafComplexInclusion Y K L (p + 1) q (p + q + 1) (by omega) +
    ((-1 : ℤˣ) ^ p) •
      (additiveTensorPresheafMap (𝟙 (K.X p)) (L.d q (q + 1)) ≫
        additiveTensorPresheafComplexInclusion Y K L p (q + 1) (p + q + 1) (by omega)) := by
  letI := additiveTensorPresheafBifunctor_preservesZero (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_preservesZero (Opens Y)
  let F := additiveTensorPresheafBifunctor (Opens Y)
  change HomologicalComplex.ιMapBifunctor K L F (.up ℕ) p q (p + q) rfl ≫
    (HomologicalComplex.mapBifunctor K L F (.up ℕ)).d (p + q) (p + q + 1) = _
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq K L F (.up ℕ)
      (show (ComplexShape.up ℕ).Rel p (p + 1) from rfl) q (p + q + 1) (by dsimp; omega),
    HomologicalComplex.mapBifunctor.d₂_eq K L F (.up ℕ)
      p (show (ComplexShape.up ℕ).Rel q (q + 1) from rfl) (p + q + 1) (by dsimp; omega)]
  change (1 : ℤˣ) •
      ((F.map (K.d p (p + 1))).app (L.X q) ≫
        HomologicalComplex.ιMapBifunctor K L F (.up ℕ) (p + 1) q (p + q + 1) _) +
    ((-1 : ℤˣ) ^ p) •
      ((F.obj (K.X p)).map (L.d q (q + 1)) ≫
        HomologicalComplex.ιMapBifunctor K L F (.up ℕ) p (q + 1) (p + q + 1) _) = _
  rw [one_smul]
  rfl

end HodgeLean.Foundations.Motives
