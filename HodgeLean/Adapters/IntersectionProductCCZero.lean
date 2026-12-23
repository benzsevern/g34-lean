module

public import HodgeLean.Adapters.IntersectionProductCCNormal
public import HodgeLean.Adapters.IntersectionProductCycle

@[expose] public section

/-! # The codimension-zero local intersection comparison -/

noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs

namespace HodgeLean.Adapters

attribute [local irreducible] cupProductOf cycleComponentSupportedInjectiveClass

/-- The supported product of two codimension-zero component classes is the fundamental class.
Source: the fundamental-class unit formula and injectivity of forgetting full support. -/
theorem a3cc2_supportedCup_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x y z : X.left) (hx : Order.coheight x = 0) (hy : Order.coheight y = 0)
    (hz : Order.coheight z = 0)
    (hle : cycleComponentAnalyticClosedSupport X z ≤
      cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y) :
    ccm16_supportedCup X (cycleComponentAnalyticClosedSupport X x)
      (cycleComponentAnalyticClosedSupport X y) 0 0
      (cycleComponentSupportedInjectiveClass X x hx)
      (cycleComponentSupportedInjectiveClass X y hy) =
    supportEnlarge X hle 0 (cycleComponentSupportedInjectiveClass X z hz) := by
  have htop : cycleComponentAnalyticClosedSupport X x ⊓
      cycleComponentAnalyticClosedSupport X y = ⊤ := by
    rw [eq_genericPoint_of_coheight_zero x hx, eq_genericPoint_of_coheight_zero y hy,
      cycleComponentAnalyticClosedSupport_genericPoint, inf_top_eq]
  apply forgetSupport_injective_of_eq_top ℚ X _ htop 0
  apply (HQ.linearEquiv X 0).symm.injective
  refine (ccm16_supportedCup_forget X _ _ 0 0
    (cycleComponentSupportedInjectiveClass X x hx)
    (cycleComponentSupportedInjectiveClass X y hy)).trans ?_
  refine Eq.trans ?_ (congrArg (HQ.linearEquiv X 0).symm
    (forgetSupport_restrict X hle 0 (cycleComponentSupportedInjectiveClass X z hz)))
  change (cupProductOf X).cup rfl (cycleComponentSheafClass (p := 0) X x hx)
    (cycleComponentSheafClass (p := 0) X y hy) = cycleComponentSheafClass (p := 0) X z hz
  rw [cycleComponentSheafClass_generic X x hx, cycleComponentSheafClass_generic X y hy,
    cycleComponentSheafClass_generic X z hz]
  exact (cupProductOf X).one_cup _

#print axioms a3cc2_supportedCup_zero

/-- In codimension zero the supported product has Serre coefficient one.
Source: `a3c_serreMult_self_genericPoint` and the supported fundamental-class product. -/
theorem a3cc2_supportedCup_serre_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x y z : X.left) (hx : Order.coheight x = 0) (hy : Order.coheight y = 0)
    (hz : Order.coheight z = 0)
    (hle : cycleComponentAnalyticClosedSupport X z ≤
      cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y) :
    ccm16_supportedCup X (cycleComponentAnalyticClosedSupport X x)
      (cycleComponentAnalyticClosedSupport X y) 0 0
      (cycleComponentSupportedInjectiveClass X x hx)
      (cycleComponentSupportedInjectiveClass X y hy) =
    a3i_serreMult X.left z x y •
      supportEnlarge X hle 0 (cycleComponentSupportedInjectiveClass X z hz) := by
  have hxz : x = z := (eq_genericPoint_of_coheight_zero x hx).trans
    (eq_genericPoint_of_coheight_zero z hz).symm
  have hm : a3i_serreMult X.left z x y = 1 := by
    rw [hxz, eq_genericPoint_of_coheight_zero y hy]
    exact a3c_serreMult_self_genericPoint X.left z
  simpa only [hm, one_smul] using a3cc2_supportedCup_zero X x y z hx hy hz hle

#print axioms a3cc2_supportedCup_serre_zero

end HodgeLean.Adapters
