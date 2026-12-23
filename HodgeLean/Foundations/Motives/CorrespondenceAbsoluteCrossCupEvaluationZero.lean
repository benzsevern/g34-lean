module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossTensorEvaluationZero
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
theorem absoluteCrossHomologyZero_projection_cup_evaluation
    (X Y : TopCat.{0}) (p : ℕ) (hd : Even (p + 1))
    (c : (rationalChains X).X (p + 1)) (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (φ : Cocycle ℚ (TopCat.toSSet.obj X) (p + 1))
    (ψ : Cocycle ℚ (TopCat.toSSet.obj Y) 0)
    (v : LinearMap.ker ((rationalChains Y).sc 0).g.hom) :
    cohomologyEquivDualHomology ℚ (TopCat.of (X × Y)) ((p + 1) + 0)
        (cup (TopCat.of (X × Y)) rfl
          (cohomologyMap ℚ (p + 1) (productFirst X Y) (cohomologyClass X (p + 1) φ))
          (cohomologyMap ℚ 0 (productSecond X Y) (cohomologyClass Y 0 ψ)))
        (absoluteCrossHomologyZero X Y p hd c hc
          (((rationalChains Y).sc 0).moduleCatHomologyClass v)) = φ.1 c * ψ.1 v.1 := by
  let t := tensorScalarCycle (rationalChains X) (rationalChains Y) (p + 1) 0
    (singularDualCycle X (p + 1) φ) (singularDualCycle Y 0 ψ)
  have h := absoluteCrossHomologyZero_evaluation_tensor X Y p hd c hc
    ((rationalProductTensorCohomologyEquiv X Y ((p + 1) + 0)).symm
      (((rationalTensorChains X Y).sc ((p + 1) + 0)).linearDual.moduleCatHomologyClass t)) v
  have hcup := tensorScalarCycle_AW_class X Y (p + 1) 0 φ ψ
  change cochainCohomologyEquiv ℚ (TopCat.of (X × Y)) ((p + 1) + 0)
    ((rationalProductTensorCohomologyEquiv X Y ((p + 1) + 0)).symm
      (((rationalTensorChains X Y).sc ((p + 1) + 0)).linearDual.moduleCatHomologyClass t)) = _ at hcup
  rw [hcup, LinearEquiv.apply_symm_apply,
    ShortComplex.linearDualHomologyEquiv_class_apply_class] at h
  change _ = tensorScalarCochain (rationalChains X) (rationalChains Y) (p + 1) 0 φ.1 ψ.1
    ((tensorChainInclusion X Y (p + 1) 0 _ rfl).hom (c ⊗ₜ[ℚ] v.1)) at h
  exact h.trans (tensorScalarCochain_self (rationalChains X) (rationalChains Y)
    (p + 1) 0 φ.1 ψ.1 c v.1)

end HodgeLean.Foundations.Motives
