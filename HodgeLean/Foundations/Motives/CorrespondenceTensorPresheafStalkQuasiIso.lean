module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorStalkComplexNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceGroupTensorComplexQuasiIso

@[expose] public section

noncomputable section
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Actual tensor maps preserve stalkwise quasi-isomorphisms between complexes with injective stalk terms. -/
theorem additiveTensorPresheafComplexMap_stalk_quasiIso (Y : TopCat.{0}) (x : Y)
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    [∀ n, Injective ((additivePresheafStalkFunctor Y x).obj (K.X n))]
    [∀ n, Injective ((additivePresheafStalkFunctor Y x).obj (L.X n))]
    [∀ n, Injective ((additivePresheafStalkFunctor Y x).obj (K'.X n))]
    [∀ n, Injective ((additivePresheafStalkFunctor Y x).obj (L'.X n))]
    (f : K ⟶ K') (g : L ⟶ L')
    [QuasiIso (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map f)]
    [QuasiIso (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map g)] :
    QuasiIso (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map
      (additiveTensorPresheafComplexMap Y f g)) := by
  let T := (additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)
  letI : ∀ n, Injective ((T.obj K).X n) := fun n =>
    inferInstanceAs (Injective ((additivePresheafStalkFunctor Y x).obj (K.X n)))
  letI : ∀ n, Injective ((T.obj L).X n) := fun n =>
    inferInstanceAs (Injective ((additivePresheafStalkFunctor Y x).obj (L.X n)))
  letI : ∀ n, Injective ((T.obj K').X n) := fun n =>
    inferInstanceAs (Injective ((additivePresheafStalkFunctor Y x).obj (K'.X n)))
  letI : ∀ n, Injective ((T.obj L').X n) := fun n =>
    inferInstanceAs (Injective ((additivePresheafStalkFunctor Y x).obj (L'.X n)))
  let u := T.map (additiveTensorPresheafComplexMap Y f g)
  let v := HomologicalComplex₂.total.map
    (additiveGroupTensorBicomplexMap (T.map f) (T.map g)) (.up ℕ)
  let e := additiveTensorStalkComplexIso Y K L x
  let e' := additiveTensorStalkComplexIso Y K' L' x
  letI : QuasiIso v := additiveGroupTensorComplexMap_quasiIso (T.map f) (T.map g)
  have hh : u ≫ e'.hom = e.hom ≫ v :=
    additiveTensorStalkComplexIso_naturality Y f g x
  haveI : QuasiIso (u ≫ e'.hom) := by
    rw [hh]
    infer_instance
  exact quasiIso_of_comp_right u e'.hom

end HodgeLean.Foundations.Motives
