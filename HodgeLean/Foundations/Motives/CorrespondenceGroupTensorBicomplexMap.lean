module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveGroupTensorBicomplex

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Two maps of abelian-group complexes induce their tensor bicomplex map. -/
def additiveGroupTensorBicomplexMap
    {K L K' L' : CochainComplex AddCommGrpCat.{0} ℕ} (f : K ⟶ K') (g : L ⟶ L') :
    additiveGroupTensorBicomplex K L ⟶ additiveGroupTensorBicomplex K' L' :=
  let B := additiveGroupTensorBifunctor.mapBifunctorHomologicalComplex (.up ℕ) (.up ℕ)
  (B.map f).app L ≫ (B.obj K').map g

end HodgeLean.Foundations.Motives
