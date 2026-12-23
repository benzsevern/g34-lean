module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexSheafificationUnit
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveStalkFunctorAdditive
public import Mathlib.Topology.Sheaves.Sheafify

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual sheafification unit on presheaf complexes is an isomorphism on every stalk complex. -/
theorem additivePresheafComplexSheafificationUnit_stalk_isIso (Y : TopCat.{0})
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) (x : Y) :
    IsIso (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map
      (additivePresheafComplexSheafificationUnit Y K)) := by
  haveI : ∀ n, IsIso
      ((((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map
        (additivePresheafComplexSheafificationUnit Y K)).f n) :=
    fun n => TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat (K.X n)
  exact HomologicalComplex.Hom.isIso_of_components _

end HodgeLean.Foundations.Motives
