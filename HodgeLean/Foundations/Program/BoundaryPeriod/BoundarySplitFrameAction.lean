module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryJointGraphAction
public import HodgeLean.Foundations.Library.Analysis.ScalarVectorCoordinates

@[expose] public section

/-! # Joint action in the splitting of an actual frame -/
noncomputable section
namespace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library
variable {E P Q C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup C] [NormedSpace ℂ C]

/-- The normalized frame is the lift of its graph through its actual splitting.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5. -/
theorem boundary_split_frame_normalized (e : E ≃L[ℂ] P × Q)
    (s : P →L[ℂ] E)
    (h : IsUnit ((ContinuousLinearMap.fst ℂ P Q).comp (e.toContinuousLinearMap.comp s))) :
    let p := (ContinuousLinearMap.fst ℂ P Q).comp e.toContinuousLinearMap
    let q := (ContinuousLinearMap.snd ℂ P Q).comp e.toContinuousLinearMap
    e.symm.toContinuousLinearMap.comp (boundary_graphInclusion (boundary_frameGraph p q s)) =
      s.comp (Ring.inverse (p.comp s)) := by
  dsimp only
  have hn := boundary_frameGraph_normalized
    ((ContinuousLinearMap.fst ℂ P Q).comp e.toContinuousLinearMap)
    ((ContinuousLinearMap.snd ℂ P Q).comp e.toContinuousLinearMap) s
    (by simpa only [ContinuousLinearMap.comp_assoc] using h)
  have he : ((ContinuousLinearMap.fst ℂ P Q).comp e.toContinuousLinearMap).prod
      ((ContinuousLinearMap.snd ℂ P Q).comp e.toContinuousLinearMap) = e.toContinuousLinearMap := by
    ext v <;> rfl
  rw [he] at hn
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg e.symm (congrArg (fun f : P →L[ℂ] P × Q ↦ f v) hn)).symm.trans
    (e.symm_apply_apply _)

/-- The joint derivative in any fixed splitting, followed by the retained
coordinate equivalence. The column uses the normalized supplied frame.
Source: G34 v1.5, Proposition 8.5; Griffiths--Harris, Ch. 1, §5. -/
theorem boundary_split_frame_joint_derivative
    (e : E ≃L[ℂ] P × Q) (b : (P →L[ℂ] Q) ≃L[ℂ] C)
    (s : P →L[ℂ] E)
    (h : IsUnit ((ContinuousLinearMap.fst ℂ P Q).comp (e.toContinuousLinearMap.comp s)))
    (g : ℂ → E →L[ℂ] E) (M : E →L[ℂ] E)
    (hg : HasDerivAt g M 0) (hgan : AnalyticAt ℂ g 0)
    (hg0 : g 0 = ContinuousLinearMap.id ℂ E) :
    let p := (ContinuousLinearMap.fst ℂ P Q).comp e.toContinuousLinearMap
    let q := (ContinuousLinearMap.snd ℂ P Q).comp e.toContinuousLinearMap
    let X := boundary_frameGraph p q s
    let A := b ((q - X.comp p).comp (M.comp (s.comp (Ring.inverse (p.comp s)))))
    HasFDerivAt (fun z : ℂ × C ↦ b (X + boundary_frameGraph p (q - X.comp p)
      ((g z.1).comp (e.symm.toContinuousLinearMap.comp (boundary_graphInclusion (b.symm z.2))))))
      ((ContinuousLinearMap.fst ℂ ℂ C).smulRight A + ContinuousLinearMap.snd ℂ ℂ C)
      (0, b X) := by
  dsimp only
  let p := (ContinuousLinearMap.fst ℂ P Q).comp e.toContinuousLinearMap
  let q := (ContinuousLinearMap.snd ℂ P Q).comp e.toContinuousLinearMap
  let X := boundary_frameGraph p q s
  let G := fun z ↦ e.toContinuousLinearMap.comp ((g z).comp e.symm.toContinuousLinearMap)
  let N := e.toContinuousLinearMap.comp (M.comp e.symm.toContinuousLinearMap)
  have hG : HasDerivAt G N 0 := by
    simpa only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_add,
      add_zero] using
      (hasDerivAt_const (0 : ℂ) e.toContinuousLinearMap).clm_comp
        (hg.clm_comp (hasDerivAt_const (0 : ℂ) e.symm.toContinuousLinearMap))
  have hGa : AnalyticAt ℂ G 0 := by
    exact ((ContinuousLinearMap.compL ℂ (P × Q) E (P × Q)).analyticAt_bilinear _).comp₂
      analyticAt_const
      (((ContinuousLinearMap.compL ℂ (P × Q) E E).analyticAt_bilinear _).comp₂ hgan analyticAt_const)
  have hG0 : G 0 = ContinuousLinearMap.id ℂ (P × Q) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [G, hg0]
  have hd := HasFDerivAt.scalarVectorCoordinates b
    (boundary_joint_graph_action_derivative G N hG hGa hG0 X)
  have hn := boundary_split_frame_normalized e s h
  change e.symm.toContinuousLinearMap.comp (boundary_graphInclusion X) =
    s.comp (Ring.inverse (p.comp s)) at hn
  have hcol : ((ContinuousLinearMap.snd ℂ P Q - X.comp (ContinuousLinearMap.fst ℂ P Q)).comp
      (N.comp (boundary_graphInclusion X))) =
      (q - X.comp p).comp (M.comp (s.comp (Ring.inverse (p.comp s)))) := by
    rw [← hn]
    ext v
    simp [N, p, q, ContinuousLinearMap.comp_apply]
  have hfun : (fun z : ℂ × C ↦ b (X + boundary_frameGraph
        (ContinuousLinearMap.fst ℂ P Q)
        (ContinuousLinearMap.snd ℂ P Q - X.comp (ContinuousLinearMap.fst ℂ P Q))
        ((G z.1).comp (boundary_graphInclusion (b.symm z.2))))) =
      (fun z : ℂ × C ↦ b (X + boundary_frameGraph p (q - X.comp p)
        ((g z.1).comp (e.symm.toContinuousLinearMap.comp (boundary_graphInclusion (b.symm z.2)))))) := by
    funext z
    simp only [boundary_frameGraph, G, p, q, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_assoc]
  dsimp only at hd
  rw [hcol, hfun] at hd
  exact hd

#print axioms boundary_split_frame_normalized
#print axioms boundary_split_frame_joint_derivative
end HodgeLean.Foundations.Program
