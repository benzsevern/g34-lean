module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Excision.OpenCover

public import Mathlib.Algebra.Category.ModuleCat.Colimits

@[expose] public section

/-! Integral simplicial chains viewed as modules rather than additive groups. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The inverse equivalence from additive groups to integral modules. -/
abbrev integerModules := (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence.inverse

instance integerModules_additive : integerModules.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The coefficient object of the inverse equivalence is the actual integral module. -/
def integerCoefficientIso : integerModules.obj (AddCommGrpCat.of ℤ) ≅ ModuleCat.of ℤ ℤ :=
  ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence.unitIso.app
    (ModuleCat.of ℤ ℤ)).symm

/-- The two integral simplicial-chain models are naturally isomorphic.
Source: Hatcher, Algebraic Topology, §2.1, singular chains. -/
def integralSimplicialIso :
    (SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ) ⋙
        integerModules.mapHomologicalComplex (.down ℕ) ≅
      (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ) :=
  SSet.chainComplexFunctorObjCompMapIso integerModules (AddCommGrpCat.of ℤ) ≪≫
    (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso integerCoefficientIso

#print axioms integralSimplicialIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
