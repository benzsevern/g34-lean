module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSmallCochains

@[expose] public section

/-! Cover-member inclusions in integral small chains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Chains on a cover member map into the actual small integral chains. -/
def smallMemberMap {ι : Type} (X : TopCat.{0}) (U : ι → Set X) (i : ι) :
    (TopCat.toSSet.obj (TopCat.of (U i))).chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (coverSmallSingularSubcomplex X U : SSet).chainComplex (ModuleCat.of ℤ ℤ) :=
  SSet.chainComplexMap (coverMemberToSmallSingularSet X U i) (ModuleCat.of ℤ ℤ)

/-- The member inclusion factors through the literal small-chain inclusion.
Source: Hatcher, Algebraic Topology, Proposition 2.21. -/
@[reassoc]
theorem smallMemberMap_comp_inclusion {ι : Type} (X : TopCat.{0})
    (U : ι → Set X) (i : ι) :
    smallMemberMap X U i ≫
      SSet.chainComplexMap (coverSmallSingularSubcomplex X U).ι (ModuleCat.of ℤ ℤ) =
    SSet.chainComplexMap (TopCat.toSSet.map (topologicalSubsetInclusion X (U i)))
      (ModuleCat.of ℤ ℤ) := by
  have h := congrArg (fun f => SSet.chainComplexMap f (ModuleCat.of ℤ ℤ))
    (coverMemberToSmallSingularSet_comp_inclusion X U i)
  simpa only [smallMemberMap, SSet.chainComplexMap, Functor.map_comp] using h

#print axioms smallMemberMap_comp_inclusion
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
