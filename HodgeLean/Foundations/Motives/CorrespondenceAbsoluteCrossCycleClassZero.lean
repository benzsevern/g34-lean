module

public import HodgeLean.Foundations.Motives.CorrespondenceFixedLeftTensorCycleZero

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
theorem absoluteCrossHomologyZero_cycle (X Y : TopCat.{0}) (p : ℕ)
    (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (v : LinearMap.ker ((rationalChains Y).sc 0).g.hom) :
    absoluteCrossHomologyZero X Y p hd c hc
        (((rationalChains Y).sc 0).moduleCatHomologyClass v) =
      (HomologicalComplex.homologyMap (tensorProductComparison X Y) ((p + 1) + 0)).hom
        (((rationalTensorChains X Y).sc ((p + 1) + 0)).moduleCatHomologyClass
          (fixedLeftTensorCycleZero X Y p c hc v)) := by
  let A := absoluteCrossShortComplexZero X Y p hd c hc
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) ((p + 1) + 0)).map (tensorProductComparison X Y)
  have hA := ShortComplex.moduleCatHomologyClass_naturality A v
  have hF := ShortComplex.moduleCatHomologyClass_naturality F
    (fixedLeftTensorCycleZero X Y p c hc v)
  have hmid : ShortComplex.moduleCatCycleMap A v =
      ShortComplex.moduleCatCycleMap F (fixedLeftTensorCycleZero X Y p c hc v) := by
    apply Subtype.ext
    change A.τ₂.hom v.1 = F.τ₂.hom
      (fixedLeftTensorCycleZero X Y p c hc v).1
    dsimp only [A]
    rw [absoluteCrossShortComplexZero_τ₂]
    rfl
  exact hA.trans ((congrArg
    (((rationalChains (TopCat.of (X × Y))).sc ((p + 1) + 0)).moduleCatHomologyClass)
    hmid).trans hF.symm)

end HodgeLean.Foundations.Motives
