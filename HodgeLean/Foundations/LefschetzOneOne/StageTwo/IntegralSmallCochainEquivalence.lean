module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSmallCochains

@[expose] public section

/-! Integral cochain homotopy equivalences for open covers. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- An open cover identifies ordinary and small integral cochains up to homotopy.
Source: Hatcher, Algebraic Topology, Proposition 2.21 and §3.1. -/
def smallCochainHomotopyEquiv {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ) :
    HomotopyEquiv
      ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).linearDualCochainComplex
      ((coverSmallSingularSubcomplex X U : SSet).chainComplex
        (ModuleCat.of ℤ ℤ)).linearDualCochainComplex :=
  HomologicalComplex.linearDualHomotopyEquiv (smallChainHomotopyEquiv X U hU hcover)

/-- The cochain homotopy equivalence retains the literal restriction map.
Source: Hatcher, Algebraic Topology, Proposition 2.21 and §3.1. -/
theorem smallCochainHomotopyEquiv_hom {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ) :
    (smallCochainHomotopyEquiv X U hU hcover).hom = smallCochainRestriction X U := by
  change HomologicalComplex.linearDualMap (smallChainHomotopyEquiv X U hU hcover).hom = _
  rw [smallChainHomotopyEquiv_hom]
  rfl

#print axioms smallCochainHomotopyEquiv_hom
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
