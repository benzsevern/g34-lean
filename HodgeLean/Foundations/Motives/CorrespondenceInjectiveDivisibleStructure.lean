module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveDivisibility

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Integer division data on an injective abelian group. -/
@[instance_reducible] def injectiveAdditiveGroupDivisible (A : AddCommGrpCat.{0}) [Injective A] :
    DivisibleBy A ℤ :=
  divisibleByOfSMulRightSurj A ℤ fun {_} hn => injectiveAdditiveGroup_zsmul_surjective A _ hn

end HodgeLean.Foundations.Motives
