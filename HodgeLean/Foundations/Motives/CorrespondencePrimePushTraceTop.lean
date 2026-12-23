module

public import HodgeLean.Foundations.Motives.CorrespondenceTopPushforward
public import HodgeLean.Foundations.Motives.CorrespondenceCycleRange

@[expose] public section

/-! # Prime trace transport in top codimension
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Zero-cycle degree transport gives trace adjunction for every degree-zero test. -/
theorem prime_pushforward_trace_top (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (f : X ⟶ Y) [IsProper f.left]
    (z : X.left) (hz : Order.coheight z = nX) (b : HQ Y (2 * (nY - nY))) :
    pairing Y nY nY (nY - nY) (by omega)
        (ccm3_cycleClass Y nY (a1p_pushforward f.left
          (by classical exact Function.locallyFinsuppWithin.single z (1 : ℚ)))) b =
      pairing X nX nX (nY - nY) (by omega)
        (cycleComponentSheafClass X z hz) (homPullback f (2 * (nY - nY)) b) := by
  classical
  let c : AlgebraicCycle X.left ℚ := Function.locallyFinsuppWithin.single z 1
  have hc : c ∈ a3i_codimCycles X.left ℚ nX :=
    a3m_single_mem_codimCycles X.left nX z hz
  have hpush := proper_pushforward_mem_codimCycles nX nY nX nY hX hY le_rfl le_rfl
    (by omega) f c hc
  have htrace : trace Y nY (ccm3_cycleClass Y nY (a1p_pushforward f.left c)) =
      trace X nX (cycleComponentSheafClass X z hz) := by
    rw [trace_cycleClass_eq_degree Y nY hY _ hpush, degree_pushforward f]
    rw [← trace_cycleClass_eq_degree X nX hX c hc]
    simp only [c, cycleClass_single X nX z hz 1, one_smul]
  obtain ⟨hex, hnorm⟩ := top_adjoint_exists_trace nX nY (nY - nY) (by omega)
    (by omega) (by omega) hY f (cycleComponentSheafClass X z hz)
  obtain ⟨a, ha⟩ := hex
  have heq : ccm3_cycleClass Y nY (a1p_pushforward f.left c) = a := by
    apply trace_injective Y nY hY
    exact htrace.trans (hnorm a ha).symm
  change pairing Y nY nY (nY - nY) _
    (ccm3_cycleClass Y nY (a1p_pushforward f.left c)) b = _
  rw [heq]
  exact ha b


#print axioms prime_pushforward_trace_top
end HodgeLean.Foundations.Motives
