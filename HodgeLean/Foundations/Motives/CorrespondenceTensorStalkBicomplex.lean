module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorStalkColumn

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual tensor-stalk comparison is an isomorphism of bicomplexes. -/
def additiveTensorStalkBicomplexIso (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) (x : Y) :
    ((((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).mapHomologicalComplex
      (.up ℕ)).obj (additiveTensorPresheafBicomplex Y K L)) ≅
    additiveGroupTensorBicomplex
      (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).obj K)
      (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).obj L) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => additiveTensorStalkColumnIso Y K L x i) (by
      intro i j hij
      apply HomologicalComplex.Hom.ext
      funext n
      change (additiveTensorPresheafStalkIso Y (K.X i) (L.X n) x).hom ≫
          (additiveGroupTensorBifunctor.map
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (K.d i j))).app
              ((L.X n).stalk x) =
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
          (additiveTensorPresheafMap (K.d i j) (𝟙 (L.X n))) ≫
            (additiveTensorPresheafStalkIso Y (K.X j) (L.X n) x).hom
      have hn := additiveTensorPresheafStalkIso_naturality Y (K.d i j) (𝟙 (L.X n)) x
      have hid : (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (𝟙 (L.X n)) =
          𝟙 ((L.X n).stalk x) :=
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map_id _
      have hid' : (additiveGroupTensorBifunctor.obj ((K.X j).stalk x)).map
          (𝟙 ((L.X n).stalk x)) = 𝟙 _ :=
        (additiveGroupTensorBifunctor.obj ((K.X j).stalk x)).map_id _
      rw [hid, hid'] at hn
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro a
      exact (ConcreteCategory.congr_hom hn a).symm)

end HodgeLean.Foundations.Motives
