module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossCupEvaluationZero
public import HodgeLean.Foundations.Motives.CorrespondenceCochainDegreeTransport

@[expose] public section

/-! # Original projection cups of other bidegrees on actual cross classes
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Foundations.Singular
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Original ordered projection cups in every other first-factor degree
annihilate the actual cross class, with the original total-degree transport.
Source: Hatcher, Algebraic Topology, §3.2, cross products and Kronecker pairing. -/
theorem absoluteCrossHomologyZero_projection_cup_other
    (X Y : TopCat.{0}) (p : ℕ) (hd : Even (p + 1))
    (c : (rationalChains X).X (p + 1)) (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (r s : ℕ) (h : r + s = (p + 1) + 0) (hr : r ≠ (p + 1))
    (φ : Cocycle ℚ (TopCat.toSSet.obj X) r) (ψ : Cocycle ℚ (TopCat.toSSet.obj Y) s)
    (v : LinearMap.ker ((rationalChains Y).sc 0).g.hom) :
    cohomologyEquivDualHomology ℚ (TopCat.of (X × Y)) ((p + 1) + 0)
        (cup (TopCat.of (X × Y)) h
          (cohomologyMap ℚ r (productFirst X Y) (cohomologyClass X r φ))
          (cohomologyMap ℚ s (productSecond X Y) (cohomologyClass Y s ψ)))
        (absoluteCrossHomologyZero X Y p hd c hc
          (((rationalChains Y).sc 0).moduleCatHomologyClass v)) = 0 := by
  let t := tensorScalarCycle (rationalChains X) (rationalChains Y) r s
    (singularDualCycle X r φ) (singularDualCycle Y s ψ)
  let b := (rationalProductTensorCohomologyEquiv X Y (r + s)).symm
    (((rationalTensorChains X Y).sc (r + s)).linearDual.moduleCatHomologyClass t)
  have he := absoluteCrossHomologyZero_evaluation_tensor X Y p hd c hc (h ▸ b) v
  have hcup := tensorScalarCycle_AW_class X Y r s φ ψ
  change cochainCohomologyEquiv ℚ (TopCat.of (X × Y)) (r + s) b = _ at hcup
  have hbt : rationalProductTensorCohomologyEquiv X Y (r + s) b =
      ((rationalTensorChains X Y).sc (r + s)).linearDual.moduleCatHomologyClass t :=
    LinearEquiv.apply_symm_apply _ _
  rw [shortCochainComparison_degree_transport, hcup, singularCup_degree_transport,
    productTensorComparison_degree_transport, hbt,
    shortCochainClass_evaluation_degree_transport (rationalTensorChains X Y)
      (r + s) ((p + 1) + 0) h t (fixedLeftTensorCycleZero X Y p c hc v)] at he
  change _ = tensorScalarCochain (rationalChains X) (rationalChains Y) r s φ.1 ψ.1
    (h.symm ▸ ((tensorChainInclusion X Y (p + 1) 0 _ rfl).hom (c ⊗ₜ[ℚ] v.1))) at he
  rw [tensorChainInclusion_degree_transport X Y (p + 1) 0 (r + s) ((p + 1) + 0)
    rfl h c v.1] at he
  exact he.trans (tensorScalarCochain_other (rationalChains X) (rationalChains Y)
    r s (p + 1) 0 h.symm (fun heq => hr heq.1.symm) φ.1 ψ.1 c v.1)

end HodgeLean.Foundations.Motives
