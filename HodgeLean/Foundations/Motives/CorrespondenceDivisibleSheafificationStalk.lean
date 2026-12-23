module

public import HodgeLean.Foundations.Motives.CorrespondenceDivisibleStalk
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.Grp.Injective

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Sheafification of a presheaf with divisible section groups has injective stalks. -/
theorem divisibleAdditivePresheaf_sheafification_stalk_injective
    (Y : TopCat.{0}) (F : TopCat.Presheaf AddCommGrpCat.{0} Y)
    [∀ U, DivisibleBy (F.obj U) ℤ] (x : Y) :
    Injective (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0})
      ((presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).obj F).obj x) := by
  letI : DivisibleBy (F.stalk x) ℤ := additivePresheafStalkDivisible Y F x
  have hF : Injective (F.stalk x) := AddCommGrpCat.injective_of_divisible (F.stalk x)
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat F
  exact Injective.of_iso
    (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      (toSheafify (Opens.grothendieckTopology Y) F))) hF

end HodgeLean.Foundations.Motives
