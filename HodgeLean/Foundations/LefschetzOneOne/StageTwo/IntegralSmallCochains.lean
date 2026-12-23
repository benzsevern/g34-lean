module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSmallChains
public import HodgeConjecture.Lemmas.Algebra.Homology.LinearDual
public import HodgeConjecture.Mathlib.AlgebraicTopology.SimplicialSet.ChainComplexSplit

@[expose] public section

/-! Restriction to cover-small integral cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular Opposite
open scoped Simplicial
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Integral cochains restrict to the actual cover-small integral chains.
Source: Hatcher, Algebraic Topology, §3.1. -/
def smallCochainRestriction {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).linearDualCochainComplex ⟶
      ((coverSmallSingularSubcomplex X U : SSet).chainComplex
        (ModuleCat.of ℤ ℤ)).linearDualCochainComplex :=
  HomologicalComplex.linearDualMap
    (SSet.chainComplexMap (coverSmallSingularSubcomplex X U).ι (ModuleCat.of ℤ ℤ))

/-- A functional on cover-small integral chains extends by zero on the other simplices.
Source: Hatcher, Algebraic Topology, §3.1. -/
theorem smallCochainRestriction_surjective {ι : Type} (X : TopCat.{0})
    (U : ι → Set X) (n : ℕ) :
    Function.Surjective ((smallCochainRestriction X U).f n) := by
  let f := (SSet.chainComplexMap (coverSmallSingularSubcomplex X U).ι
    (ModuleCat.of ℤ ℤ)).f n
  letI : IsSplitMono f := SSet.isSplitMono_chainComplexMap_f
    (coverSmallSingularSubcomplex X U).ι (ModuleCat.of ℤ ℤ) n Subtype.val_injective
  intro φ
  change Module.Dual ℤ
    (((coverSmallSingularSubcomplex X U : SSet).chainComplex (ModuleCat.of ℤ ℤ)).X n) at φ
  refine ⟨φ.comp (retraction f).hom, ?_⟩
  apply LinearMap.ext
  intro z
  change φ (retraction f (f z)) = φ z
  exact congrArg φ (ConcreteCategory.congr_hom (IsSplitMono.id f) z)

#print axioms smallCochainRestriction_surjective
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
