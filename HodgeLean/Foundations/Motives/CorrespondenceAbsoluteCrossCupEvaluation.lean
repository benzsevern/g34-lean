module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossTensorEvaluation
public import HodgeLean.Foundations.Library.Singular.ProductTensorCupClass

@[expose] public section

/-! # Original ordered projection cups evaluated on actual cross classes
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Foundations.Singular
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An original ordered projection cup in the selected bidegree evaluates on
the actual absolute cross class by the original product of factor evaluations.
Source: Hatcher, Algebraic Topology, §3.2, cross products and Kronecker pairing. -/
theorem absoluteCrossHomologyPositive_projection_cup_evaluation
    (X Y : TopCat.{0}) (d q : ℕ) (hd : Even d) (hpos : 0 < d)
    (c : (rationalChains X).X d) (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (φ : Cocycle ℚ (TopCat.toSSet.obj X) d)
    (ψ : Cocycle ℚ (TopCat.toSSet.obj Y) (q + 1))
    (v : LinearMap.ker ((rationalChains Y).sc (q + 1)).g.hom) :
    cohomologyEquivDualHomology ℚ (TopCat.of (X × Y)) (d + (q + 1))
        (cup (TopCat.of (X × Y)) rfl
          (cohomologyMap ℚ d (productFirst X Y) (cohomologyClass X d φ))
          (cohomologyMap ℚ (q + 1) (productSecond X Y) (cohomologyClass Y (q + 1) ψ)))
        (absoluteCrossHomologyPositive X Y d q hd hpos c hc
          (((rationalChains Y).sc (q + 1)).moduleCatHomologyClass v)) = φ.1 c * ψ.1 v.1 := by
  let t := tensorScalarCycle (rationalChains X) (rationalChains Y) d (q + 1)
    (singularDualCycle X d φ) (singularDualCycle Y (q + 1) ψ)
  have h := absoluteCrossHomologyPositive_evaluation_tensor X Y d q hd hpos c hc
    ((rationalProductTensorCohomologyEquiv X Y (d + (q + 1))).symm
      (((rationalTensorChains X Y).sc (d + (q + 1))).linearDual.moduleCatHomologyClass t)) v
  have hcup := tensorScalarCycle_AW_class X Y d (q + 1) φ ψ
  change cochainCohomologyEquiv ℚ (TopCat.of (X × Y)) (d + (q + 1))
    ((rationalProductTensorCohomologyEquiv X Y (d + (q + 1))).symm
      (((rationalTensorChains X Y).sc (d + (q + 1))).linearDual.moduleCatHomologyClass t)) = _ at hcup
  rw [hcup, LinearEquiv.apply_symm_apply,
    ShortComplex.linearDualHomologyEquiv_class_apply_class] at h
  change _ = tensorScalarCochain (rationalChains X) (rationalChains Y) d (q + 1) φ.1 ψ.1
    ((tensorChainInclusion X Y d (q + 1) _ rfl).hom (c ⊗ₜ[ℚ] v.1)) at h
  exact h.trans (tensorScalarCochain_self (rationalChains X) (rationalChains Y)
    d (q + 1) φ.1 ψ.1 c v.1)

end HodgeLean.Foundations.Motives
