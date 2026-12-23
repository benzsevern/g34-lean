module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorEvenBoundary
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossHomology

@[expose] public section

/-! # Actual tensor cycles representing original fixed-left cross classes
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Insert an original even cycle and an original second-factor cycle in their
actual tensor bidegree, retaining the actual tensor cycle condition.
Source: Hatcher, Algebraic Topology, §3.2, cross products of cycles. -/
def fixedLeftRelativeTensorCyclePositive (X : TopCat.{0}) (P : TopPair.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (v : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc (q + 1)).g.hom) :
    LinearMap.ker ((rightRelativeTensorChains X P).sc (d + (q + 1))).g.hom :=
  ⟨(rightRelativeTensorFixedLeft X P d (q + 1) c).hom v.1, by
    have hv := v.2
    change (((relativeChainFunctor ℚ).obj P).d (q + 1) ((ComplexShape.down ℕ).next (q + 1))).hom v.1 = 0 at hv
    rw [ChainComplex.next_nat_succ] at hv
    change relativeBoundary ℚ P q v.1 = 0 at hv
    have h := LinearMap.congr_fun
      (rightRelativeTensorFixedLeft_boundary_even X P d q hd hpos c hc) v.1
    simp only [LinearMap.comp_apply] at h
    rw [hv, map_zero] at h
    change ((rightRelativeTensorChains X P).d (d + (q + 1))
      ((ComplexShape.down ℕ).next (d + (q + 1)))).hom _ = 0
    have hnext : (ComplexShape.down ℕ).next (d + (q + 1)) = d + q := by
      rw [show d + (q + 1) = (d + q) + 1 by omega, ChainComplex.next_nat_succ]
    rw [hnext]
    exact h⟩

end HodgeLean.Foundations.Motives
