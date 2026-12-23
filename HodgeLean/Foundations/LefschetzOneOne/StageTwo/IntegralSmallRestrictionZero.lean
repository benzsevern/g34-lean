module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSmallMembers

@[expose] public section

/-! Vanishing on integral small chains implies local vanishing. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- A cochain zero on all subordinate chains is zero on every member.
Source: Hatcher, Algebraic Topology, Proposition 2.21 and §3.1. -/
theorem member_zero_of_smallRestriction_zero {ι : Type} (X : TopCat.{0})
    (U : ι → Set X) (n : ℕ)
    (φ : Module.Dual ℤ (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X n))
    (hφ : (smallCochainRestriction X U).f n φ = 0) (i : ι) :
    (HomologicalComplex.linearDualMap
      (SSet.chainComplexMap (TopCat.toSSet.map (topologicalSubsetInclusion X (U i)))
        (ModuleCat.of ℤ ℤ))).f n φ = 0 := by
  apply LinearMap.ext
  intro c
  have hc := LinearMap.congr_fun hφ ((smallMemberMap X U i).f n c)
  have he := HomologicalComplex.congr_hom (smallMemberMap_comp_inclusion X U i) n
  change φ ((SSet.chainComplexMap
    (TopCat.toSSet.map (topologicalSubsetInclusion X (U i))) (ModuleCat.of ℤ ℤ)).f n c) = 0
  calc
    _ = φ ((SSet.chainComplexMap (coverSmallSingularSubcomplex X U).ι
      (ModuleCat.of ℤ ℤ)).f n ((smallMemberMap X U i).f n c)) :=
        congrArg φ (ConcreteCategory.congr_hom he c).symm
    _ = 0 := hc

#print axioms member_zero_of_smallRestriction_zero
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
