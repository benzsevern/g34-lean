module

public import Mathlib.Algebra.Homology.Additive
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorPresheafBicomplex
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveGroupTensorBicomplex
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveStalkFunctorColimits
public import HodgeLean.Foundations.Motives.CorrespondenceTensorStalkNaturality

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual tensor-stalk comparison is an isomorphism on each bicomplex column. -/
def additiveTensorStalkColumnIso (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) (x : Y) (i : ℕ) :
    ((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).obj
      ((additiveTensorPresheafBicomplex Y K L).X i) ≅
    (additiveGroupTensorBicomplex
      (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).obj K)
      (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).obj L)).X i :=
  HomologicalComplex.Hom.isoOfComponents
    (fun j => additiveTensorPresheafStalkIso Y (K.X i) (L.X j) x) (by
      intro j k hjk
      change (additiveTensorPresheafStalkIso Y (K.X i) (L.X j) x).hom ≫
          (additiveGroupTensorBifunctor.obj ((K.X i).stalk x)).map
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (L.d j k)) =
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
          (additiveTensorPresheafMap (𝟙 (K.X i)) (L.d j k)) ≫
            (additiveTensorPresheafStalkIso Y (K.X i) (L.X k) x).hom
      have hn := additiveTensorPresheafStalkIso_naturality Y (𝟙 (K.X i)) (L.d j k) x
      have hid : (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (𝟙 (K.X i)) =
          𝟙 ((K.X i).stalk x) :=
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map_id (K.X i)
      have hid' : additiveGroupTensorBifunctor.map (𝟙 ((K.X i).stalk x)) =
          𝟙 (additiveGroupTensorBifunctor.obj ((K.X i).stalk x)) :=
        additiveGroupTensorBifunctor.map_id _
      rw [hid, hid', NatTrans.id_app, Category.id_comp] at hn
      exact hn.symm)

end HodgeLean.Foundations.Motives
