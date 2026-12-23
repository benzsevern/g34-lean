module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationStalkQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafStalkQuasiIso

@[expose] public section

noncomputable section
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Actual sheafified tensor maps preserve stalkwise quasi-isomorphisms with injective stalk terms. -/
theorem additiveSheafifiedTensorComplexMap_quasiIso (Y : TopCat.{0})
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    [hK : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj (K.X n))]
    [hL : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj (L.X n))]
    [hK' : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj (K'.X n))]
    [hL' : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj (L'.X n))]
    (f : K ⟶ K') (g : L ⟶ L')
    (hf : ∀ x : Y, QuasiIso
      (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map f))
    (hg : ∀ x : Y, QuasiIso
      (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map g)) :
    QuasiIso ((additiveSheafificationComplexFunctor Y).map
      (additiveTensorPresheafComplexMap Y f g)) := by
  apply additiveSheafificationComplexMap_quasiIso_of_stalk Y
  intro x
  letI := hK x
  letI := hL x
  letI := hK' x
  letI := hL' x
  haveI := hf x
  haveI := hg x
  exact additiveTensorPresheafComplexMap_stalk_quasiIso Y x f g

end HodgeLean.Foundations.Motives
