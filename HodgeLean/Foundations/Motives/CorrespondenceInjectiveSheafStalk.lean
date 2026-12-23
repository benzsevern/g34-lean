module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveSheafSections
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveDivisibleStructure
public import HodgeLean.Foundations.Motives.CorrespondenceDivisibleStalk

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Stalks of an injective additive sheaf are injective abelian groups. -/
theorem injectiveAdditiveSheaf_stalk (Y : TopCat.{0})
    (F : TopCat.Sheaf AddCommGrpCat.{0} Y) [Injective F] (x : Y) :
    Injective (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) F.obj x) := by
  letI (U : (Opens Y)ᵒᵖ) : DivisibleBy (F.obj.obj U) ℤ := by
    haveI := injectiveAdditiveSheaf_sections Y F U.unop
    exact injectiveAdditiveGroupDivisible _
  letI : DivisibleBy (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) F.obj x) ℤ :=
    additivePresheafStalkDivisible Y F.obj x
  exact AddCommGrpCat.injective_of_divisible (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) F.obj x)

end HodgeLean.Foundations.Motives
