module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import HodgeLean.Foundations.Library.Analysis.ProductDerivative
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryFrameGraphAction

@[expose] public section

/-! # The joint derivative of the normalized action in graph coordinates -/
noncomputable section
namespace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library
variable {P Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]

/-- The centered graph action has the logarithmic generator in its scalar
direction and the identity in its graph-coordinate direction.
Source: G34 v1.5, Proposition 8.5; Griffiths--Harris, Ch. 1, §5. -/
theorem boundary_joint_graph_action_derivative
    (g : ℂ → (P × Q) →L[ℂ] P × Q) (M : (P × Q) →L[ℂ] P × Q)
    (hg : HasDerivAt g M 0) (hgan : AnalyticAt ℂ g 0)
    (hg0 : g 0 = ContinuousLinearMap.id ℂ (P × Q)) (X : P →L[ℂ] Q) :
    let p := ContinuousLinearMap.fst ℂ P Q
    let q := ContinuousLinearMap.snd ℂ P Q - X.comp p
    let A := q.comp (M.comp (boundary_graphInclusion X))
    HasFDerivAt
      (fun z : ℂ × (P →L[ℂ] Q) ↦ X +
        boundary_frameGraph p q ((g z.1).comp (boundary_graphInclusion z.2)))
      ((ContinuousLinearMap.fst ℂ ℂ (P →L[ℂ] Q)).smulRight A +
        ContinuousLinearMap.snd ℂ ℂ (P →L[ℂ] Q)) (0, X) := by
  let p := ContinuousLinearMap.fst ℂ P Q
  let q := ContinuousLinearMap.snd ℂ P Q - X.comp p
  let act := fun z : ℂ × (P →L[ℂ] Q) ↦ X +
    boundary_frameGraph p q ((g z.1).comp (boundary_graphInclusion z.2))
  have hhead (Y : P →L[ℂ] Q) : p.comp (boundary_graphInclusion Y) = 1 := by
    ext v; rfl
  have htail (Y : P →L[ℂ] Q) : q.comp (boundary_graphInclusion Y) = Y - X := by
    ext v
    simp only [q, p, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, boundary_graphInclusion,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hs : AnalyticAt ℂ (fun z : ℂ × (P →L[ℂ] Q) ↦
      (g z.1).comp (boundary_graphInclusion z.2)) (0, X) := by
    have h1 := hgan.comp (f := fun z : ℂ × (P →L[ℂ] Q) ↦ z.1) (x := (0, X)) ((ContinuousLinearMap.fst ℂ ℂ (P →L[ℂ] Q)).analyticAt (0, X))
    have h2 := (boundary_graphInclusion_analytic X).comp
      (f := fun z : ℂ × (P →L[ℂ] Q) ↦ z.2) (x := (0, X))
      ((ContinuousLinearMap.snd ℂ ℂ (P →L[ℂ] Q)).analyticAt (0, X))
    exact ((ContinuousLinearMap.compL ℂ P (P × Q) (P × Q)).analyticAt_bilinear _).comp₂ h1 h2
  have hunit : IsUnit (p.comp ((g 0).comp (boundary_graphInclusion X))) := by
    rw [hg0, ContinuousLinearMap.id_comp, hhead]
    exact isUnit_one
  have ha : DifferentiableAt ℂ act (0, X) := by
    exact (analyticAt_const.add (boundary_frameGraph_analytic p q hs hunit)).differentiableAt
  have hA := boundary_frameGraph_action_derivative p (ContinuousLinearMap.snd ℂ P Q)
    (boundary_graphInclusion X) (by rw [hhead]; exact isUnit_one) g M hg hg0
  have hX : boundary_frameGraph p (ContinuousLinearMap.snd ℂ P Q)
      (boundary_graphInclusion X) = X := by
    rw [boundary_frameGraph, hhead, Ring.inverse_one]
    rfl
  have hfirst : HasDerivAt (fun z ↦ act (z, X))
      (q.comp (M.comp (boundary_graphInclusion X))) 0 := by
    rw [hX] at hA
    simp only [hhead, Ring.inverse_one] at hA
    have h := hA.const_add X
    simpa only [hhead, Ring.inverse_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id, act, q, boundary_frameGraph, ContinuousLinearMap.comp_assoc] using h
  have hsecond_eq : (fun Y ↦ act (0, Y)) = id := by
    funext Y
    change X + boundary_frameGraph p q ((g 0).comp (boundary_graphInclusion Y)) = Y
    rw [hg0, ContinuousLinearMap.id_comp, boundary_frameGraph, hhead,
      Ring.inverse_one, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, htail]
    abel
  have hsecond : HasFDerivAt (fun Y ↦ act (0, Y))
      (ContinuousLinearMap.id ℂ (P →L[ℂ] Q)) X := by
    rw [hsecond_eq]
    exact hasFDerivAt_id X
  have h := hasFDerivAt_of_scalar_partials act X _ _ ha hfirst hsecond
  simpa only [ContinuousLinearMap.id_comp] using h

#print axioms boundary_joint_graph_action_derivative
end HodgeLean.Foundations.Program
