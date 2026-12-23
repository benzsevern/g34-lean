module

public import HodgeLean.Foundations.Motives.CorrespondenceCycleClassPushIso
public import HodgeLean.Foundations.Motives.CorrespondenceTraceIso
public import HodgeLean.Adapters.AbelianHomPullbackDegrees

@[expose] public section

/-! # Prime trace transport under algebraic isomorphisms
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An algebraic isomorphism satisfies prime trace adjunction in every
codimension, with the actual component class and every complementary test.
Source: Fulton, Intersection Theory, second edition, §§1.4, 19.1. -/
theorem prime_pushforward_trace_iso {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsIso f] (n p : ℕ)
    (hX : TopologicalSpace.dim X.left = n) (hY : TopologicalSpace.dim Y.left = n)
    (hp : p ≤ n) (z : X.left) (hz : Order.coheight z = p)
    (b : HQ Y (2 * (n - p))) :
    pairing Y n p (n - p) (by omega)
        (ccm3_cycleClass Y p (a1p_pushforward f.left
          (by classical exact Function.locallyFinsuppWithin.single z (1 : ℚ)))) b =
      pairing X n p (n - p) (by omega)
        (cycleComponentSheafClass X z hz) (homPullback f (2 * (n - p)) b) := by
  classical
  let c : AlgebraicCycle X.left ℚ := Function.locallyFinsuppWithin.single z 1
  have hc : c ∈ a3i_codimCycles X.left ℚ p := a3m_single_mem_codimCycles X.left p z hz
  have hclass : ccm3_cycleClass X p c = cycleComponentSheafClass X z hz := by
    simpa only [c, one_smul] using cycleClass_single X p z hz (1 : ℚ)
  change pairing Y n p (n - p) _ (ccm3_cycleClass Y p (a1p_pushforward f.left c)) b = _
  rw [cycleClass_pushforward_iso f p c hc, hclass]
  have hcomp : homPullback f (2 * p)
      (homPullback (inv f) (2 * p) (cycleComponentSheafClass X z hz)) =
        cycleComponentSheafClass X z hz := by
    rw [← LinearMap.comp_apply, ← spec_homPullback_comp, IsIso.hom_inv_id,
      spec_homPullback_id, LinearMap.id_apply]
  unfold pairing
  rw [← trace_homPullback_iso f n hX hY, spec_homPullback_cup, hcomp]

#print axioms prime_pushforward_trace_iso
end HodgeLean.Foundations.Motives
