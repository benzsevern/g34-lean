module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossChain
public import HodgeLean.Foundations.Motives.CorrespondenceFixedLeftTensorBoundaryZero

@[expose] public section

/-! # Absolute cross boundaries on zero-dimensional input chains
-/
noncomputable section
open CategoryTheory
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Crossing a positive-degree cycle with a zero-chain gives an absolute cycle.
Source: Hatcher, Algebraic Topology, §3.2, boundary of cross products. -/
theorem absoluteCrossChainFixedLeft_boundary_zero (X Y : TopCat.{0}) (p : ℕ)
    (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) :
    ((rationalChains (TopCat.of (X × Y))).d ((p + 1) + 0) p).hom.comp
      (absoluteCrossChainFixedLeft X Y (p + 1) 0 c) = 0 := by
  ext v
  have h := congrArg (fun k => k.hom (tensorChainFixedLeft X Y (p + 1) 0 c v))
    ((tensorProductComparison X Y).comm ((p + 1) + 0) p)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [tensorChainFixedLeft_boundary_zero X Y p c hc v, map_zero] at h
  exact h

end HodgeLean.Foundations.Motives
