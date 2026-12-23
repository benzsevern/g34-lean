module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorStalkBicomplex
public import HodgeLean.Foundations.Motives.CorrespondenceTensorBicomplexMapComponent
public import HodgeLean.Foundations.Motives.CorrespondenceGroupTensorBicomplexMap

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual tensor-stalk bicomplex isomorphism respects maps of both input complexes. -/
theorem additiveTensorStalkBicomplexIso_naturality (Y : TopCat.{0})
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') (x : Y) :
    (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).mapHomologicalComplex
      (.up ℕ)).map (additiveTensorPresheafBicomplexMap Y f g) ≫
        (additiveTensorStalkBicomplexIso Y K' L' x).hom =
    (additiveTensorStalkBicomplexIso Y K L x).hom ≫ additiveGroupTensorBicomplexMap
      (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map f)
      (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map g) := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply HomologicalComplex.Hom.ext
  funext j
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      (((additiveTensorPresheafBicomplexMap Y f g).f i).f j) ≫
        (additiveTensorPresheafStalkIso Y (K'.X i) (L'.X j) x).hom = _
  rw [additiveTensorPresheafBicomplexMap_f_f]
  exact additiveTensorPresheafStalkIso_naturality Y (f.f i) (g.f j) x

end HodgeLean.Foundations.Motives
