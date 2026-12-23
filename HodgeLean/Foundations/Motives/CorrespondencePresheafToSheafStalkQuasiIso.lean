module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexToSheaf
public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexUnitStalk
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafStalkHomology
public import Mathlib.Algebra.Homology.QuasiIso

@[expose] public section

noncomputable section
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- A quasi-isomorphism out of actual sheafification gives a stalkwise quasi-isomorphism from the presheaf complex. -/
theorem additivePresheafComplexToSheaf_stalk_quasiIso (Y : TopCat.{0})
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    (f : (additiveSheafificationComplexFunctor Y).obj K ⟶ I) [QuasiIso f] (x : Y) :
    QuasiIso (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map
      (additivePresheafComplexToSheaf Y K I f)) := by
  let T := (additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  haveI : IsIso (T.map (additivePresheafComplexSheafificationUnit Y K)) :=
    additivePresheafComplexSheafificationUnit_stalk_isIso Y K x
  haveI : QuasiIso (T.map (R.map f)) := by
    change QuasiIso (((additiveSheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map f)
    infer_instance
  change QuasiIso (T.map (additivePresheafComplexSheafificationUnit Y K ≫ R.map f))
  rw [T.map_comp]
  infer_instance

end HodgeLean.Foundations.Motives
