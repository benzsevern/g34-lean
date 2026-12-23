module

public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.CoefficientBaseChange
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FunctionalChainMaps

@[expose] public section

/-! Integral singular chain bases retain the literal simplex generators. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular
open scoped Simplicial
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The actual integral singular simplex basis. -/
def integralSimplexBasis (X : TopCat.{0}) (n : ℕ) :
    Module.Basis ((TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))) ℤ
      (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X n) :=
  (Finsupp.basisSingleOne (R := ℤ)).map (chainGroupFinsuppIso ℤ X n).symm.toLinearEquiv

/-- A basis vector is exactly the singular simplex with coefficient one. -/
theorem integralSimplexBasis_apply (X : TopCat.{0}) (n : ℕ)
    (s : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))) :
    integralSimplexBasis X n s =
      ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s).hom 1 := by
  apply (chainGroupFinsuppIso ℤ X n).toLinearEquiv.injective
  rw [chainGroupFinsuppIso_iota]
  change (chainGroupFinsuppIso ℤ X n).toLinearEquiv
    ((chainGroupFinsuppIso ℤ X n).toLinearEquiv.symm (Finsupp.single s 1)) = _
  exact LinearEquiv.apply_symm_apply _ _

#print axioms integralSimplexBasis_apply
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
