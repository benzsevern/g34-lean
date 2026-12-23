module

public import HodgeLean.Foundations.Motives.CorrespondenceFixedLeftTensorCycle

@[expose] public section

/-! # Original absolute cross homology represented by actual tensor cycles
-/
noncomputable section
open CategoryTheory
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual absolute cross class of a represented second-factor class is
the original tensor-to-product image of its actual fixed-left tensor cycle.
Source: Hatcher, Algebraic Topology, §3.2, cross products of cycles. -/
theorem absoluteCrossHomologyPositive_cycle (X Y : TopCat.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (v : LinearMap.ker ((rationalChains Y).sc (q + 1)).g.hom) :
    absoluteCrossHomologyPositive X Y d q hd hpos c hc
        (((rationalChains Y).sc (q + 1)).moduleCatHomologyClass v) =
      (HomologicalComplex.homologyMap (tensorProductComparison X Y) (d + (q + 1))).hom
        (((rationalTensorChains X Y).sc (d + (q + 1))).moduleCatHomologyClass
          (fixedLeftTensorCyclePositive X Y d q hd hpos c hc v)) := by
  let A := absoluteCrossShortComplexPositive X Y d q hd hpos c hc
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) (d + (q + 1))).map (tensorProductComparison X Y)
  have hA := ShortComplex.moduleCatHomologyClass_naturality A v
  have hF := ShortComplex.moduleCatHomologyClass_naturality F
    (fixedLeftTensorCyclePositive X Y d q hd hpos c hc v)
  have hmid : ShortComplex.moduleCatCycleMap A v =
      ShortComplex.moduleCatCycleMap F (fixedLeftTensorCyclePositive X Y d q hd hpos c hc v) := by
    apply Subtype.ext
    change A.τ₂.hom v.1 = F.τ₂.hom
      (fixedLeftTensorCyclePositive X Y d q hd hpos c hc v).1
    dsimp only [A]
    rw [absoluteCrossShortComplexPositive_τ₂]
    rfl
  exact hA.trans ((congrArg
    (((rationalChains (TopCat.of (X × Y))).sc (d + (q + 1))).moduleCatHomologyClass)
    hmid).trans hF.symm)

end HodgeLean.Foundations.Motives
