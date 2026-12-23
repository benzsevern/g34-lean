module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorStalkComplex
public import HodgeLean.Foundations.Motives.CorrespondenceTensorStalkBicomplexNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceTotalFunctorIsoNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexMap

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual tensor-stalk isomorphism of total complexes is natural in both inputs. -/
theorem additiveTensorStalkComplexIso_naturality (Y : TopCat.{0})
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') (x : Y) :
    ((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map
      (additiveTensorPresheafComplexMap Y f g) ≫
        (additiveTensorStalkComplexIso Y K' L' x).hom =
    (additiveTensorStalkComplexIso Y K L x).hom ≫ HomologicalComplex₂.total.map
      (additiveGroupTensorBicomplexMap
        (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map f)
        (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map g)) (.up ℕ) := by
  simp only [additiveTensorStalkComplexIso, additiveTensorPresheafComplexMap, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, additiveFunctorTotalIso_naturality
    (additivePresheafStalkFunctor Y x) (.up ℕ) (additiveTensorPresheafBicomplexMap Y f g),
    Category.assoc]
  congr 1
  change HomologicalComplex₂.total.map _ (.up ℕ) ≫
      HomologicalComplex₂.total.map _ (.up ℕ) =
    HomologicalComplex₂.total.map _ (.up ℕ) ≫ HomologicalComplex₂.total.map _ (.up ℕ)
  rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp,
    additiveTensorStalkBicomplexIso_naturality Y f g x]

end HodgeLean.Foundations.Motives
