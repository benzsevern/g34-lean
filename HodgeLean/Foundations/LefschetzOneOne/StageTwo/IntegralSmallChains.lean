module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSimplicialComparison

@[expose] public section

/-! Small integral chains in the actual category of integral modules. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Small-chain approximation retains the actual integral-module chain complexes.
Source: Hatcher, Algebraic Topology, Proposition 2.21. -/
def smallChainHomotopyEquiv {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ) :
    HomotopyEquiv
      ((coverSmallSingularSubcomplex X U : SSet).chainComplex (ModuleCat.of ℤ ℤ))
      ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)) :=
  (HomotopyEquiv.ofIso (integralSimplicialIso.app
      (coverSmallSingularSubcomplex X U : SSet)).symm).trans
    ((integerModules.mapHomotopyEquiv
      (coverSmallChainHomotopyEquiv_of_openCover X U hU hcover)).trans
        (HomotopyEquiv.ofIso (integralSimplicialIso.app (TopCat.toSSet.obj X))))

/-- The module-chain homotopy equivalence has the literal small-chain inclusion as its forward map.
Source: Hatcher, Algebraic Topology, Proposition 2.21. -/
theorem smallChainHomotopyEquiv_hom {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ) :
    (smallChainHomotopyEquiv X U hU hcover).hom =
      SSet.chainComplexMap (coverSmallSingularSubcomplex X U).ι (ModuleCat.of ℤ ℤ) := by
  change (integralSimplicialIso.app (coverSmallSingularSubcomplex X U : SSet)).inv ≫
    (integerModules.mapHomologicalComplex (.down ℕ)).map
      (coverSmallChainHomotopyEquiv_of_openCover X U hU hcover).hom ≫
    (integralSimplicialIso.app (TopCat.toSSet.obj X)).hom = _
  rw [coverSmallChainHomotopyEquiv_of_openCover_hom]
  have h := integralSimplicialIso.hom.naturality (coverSmallSingularSubcomplex X U).ι
  change (integerModules.mapHomologicalComplex (.down ℕ)).map
      (coverSmallIntegralSingularChainInclusion X U) ≫
      (integralSimplicialIso.app (TopCat.toSSet.obj X)).hom =
    (integralSimplicialIso.app (coverSmallSingularSubcomplex X U : SSet)).hom ≫
      SSet.chainComplexMap (coverSmallSingularSubcomplex X U).ι (ModuleCat.of ℤ ℤ) at h
  rw [h, Iso.inv_hom_id_assoc]

#print axioms smallChainHomotopyEquiv_hom
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
