module

public import Mathlib.CategoryTheory.Whiskering
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafificationFunctor
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveStalkFunctor
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafStalkFunctor
public import Mathlib.Topology.Sheaves.Sheafify

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual sheafification unit gives a natural isomorphism on additive stalks. -/
def additiveSheafificationStalkIso (Y : TopCat.{0}) (x : Y) :
    additivePresheafStalkFunctor Y x ≅
      additiveSheafificationFunctor Y ⋙ additiveSheafStalkFunctor Y x := by
  let η := Functor.whiskerRight
    (sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat).unit
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat x)
  haveI : ∀ F, IsIso (η.app F) := fun F =>
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat F
  haveI : IsIso η := NatIso.isIso_of_isIso_app η
  exact asIso η

end HodgeLean.Foundations.Motives
