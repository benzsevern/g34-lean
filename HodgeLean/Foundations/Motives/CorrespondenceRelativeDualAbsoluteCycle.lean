module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeDualCycleMap
public import HodgeLean.Foundations.Library.Singular.ProductModels

@[expose] public section

/-! # Actual absolute cycles underlying relative dual cycles -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Pull back an actual relative dual cocycle through the original quotient projection. -/
def relativeDualCycleToAbsolute (P : TopPair.{0}) (n : ℕ)
    (u : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc n).f.hom.dualMap) :
    LinearMap.ker ((rationalChains P.fst).sc n).f.hom.dualMap :=
  ShortComplex.moduleCatCycleMap
    (ShortComplex.linearDualMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).map
        (relativeChainProjection ℚ P))) u

/-- Its underlying cochain is the original absolute cochain of the relative cocycle. -/
theorem relativeDualCycleToAbsolute_cochain (P : TopPair.{0}) (n : ℕ)
    (u : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc n).f.hom.dualMap) :
    (relativeDualCycleToAbsolute P n u).1 = relativeCochainToAbsolute ℚ P n u.1 := rfl

/-- The represented class forgets support by the original absolute cohomology map. -/
theorem relativeDualCycleToAbsolute_class (P : TopPair.{0}) (n : ℕ)
    (u : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc n).f.hom.dualMap) :
    relativeCohomologyToAbsolute ℚ P n (relativeCupDualClass ((relativeChainFunctor ℚ).obj P) n u) =
      relativeCupDualClass (rationalChains P.fst) n (relativeDualCycleToAbsolute P n u) := by
  exact relativeCupDualClass_naturality (relativeChainProjection ℚ P) n u

end HodgeLean.Foundations.Motives
