module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorCycle

@[expose] public section

/-! # Original relative cross homology represented by actual tensor cycles
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual relative cross class of a represented second-factor class is
the original tensor-to-product image of its actual fixed-left tensor cycle.
Source: Hatcher, Algebraic Topology, §3.2, cross products of cycles. -/
theorem rightRelativeCrossHomologyPositive_cycle (X : TopCat.{0}) (P : TopPair.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (v : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc (q + 1)).g.hom) :
    rightRelativeCrossHomologyPositive X P d q hd hpos c hc
        ((((relativeChainFunctor ℚ).obj P).sc (q + 1)).moduleCatHomologyClass v) =
      (HomologicalComplex.homologyMap (rightRelativeProductComparison X P) (d + (q + 1))).hom
        (((rightRelativeTensorChains X P).sc (d + (q + 1))).moduleCatHomologyClass
          (fixedLeftRelativeTensorCyclePositive X P d q hd hpos c hc v)) := by
  let A := rightRelativeCrossShortComplexPositive X P d q hd hpos c hc
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) (d + (q + 1))).map (rightRelativeProductComparison X P)
  have hA := ShortComplex.moduleCatHomologyClass_naturality A v
  have hF := ShortComplex.moduleCatHomologyClass_naturality F
    (fixedLeftRelativeTensorCyclePositive X P d q hd hpos c hc v)
  have hmid : ShortComplex.moduleCatCycleMap A v =
      ShortComplex.moduleCatCycleMap F (fixedLeftRelativeTensorCyclePositive X P d q hd hpos c hc v) := by
    apply Subtype.ext
    change A.τ₂.hom v.1 = F.τ₂.hom
      (fixedLeftRelativeTensorCyclePositive X P d q hd hpos c hc v).1
    dsimp only [A]
    rw [rightRelativeCrossShortComplexPositive_τ₂]
    rfl
  exact hA.trans ((congrArg
    ((((relativeChainFunctor ℚ).obj (rightProductPair X P)).sc (d + (q + 1))).moduleCatHomologyClass)
    hmid).trans hF.symm)

end HodgeLean.Foundations.Motives
