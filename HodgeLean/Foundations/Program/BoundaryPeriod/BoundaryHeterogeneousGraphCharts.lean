module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryGraphInverseCharts
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryFrameGraph

@[expose] public section

/-! # Graph changes between different retained complements -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program
variable {P Q R : Type*}
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [NormedAddCommGroup R] [NormedSpace ℂ R]

/-- Graph coordinates after a marking between two possibly different complements.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5. -/
def boundary_betweenGraphCharts (g : (P × R) →L[ℂ] P × Q) (X : P →L[ℂ] R) : P →L[ℂ] Q :=
  boundary_frameGraph (ContinuousLinearMap.fst ℂ P Q) (ContinuousLinearMap.snd ℂ P Q)
    (g.comp (boundary_graphInclusion X))

/-- The normalized transported frame is the literal target graph inclusion.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5. -/
theorem boundary_betweenGraphCharts_frame (g : (P × R) →L[ℂ] P × Q) (X : P →L[ℂ] R)
    (h : IsUnit ((ContinuousLinearMap.fst ℂ P Q).comp (g.comp (boundary_graphInclusion X)))) :
    (g.comp (boundary_graphInclusion X)).comp
      (Ring.inverse ((ContinuousLinearMap.fst ℂ P Q).comp (g.comp (boundary_graphInclusion X)))) =
      boundary_graphInclusion (boundary_betweenGraphCharts g X) := by
  have hn := boundary_frameGraph_normalized (ContinuousLinearMap.fst ℂ P Q)
    (ContinuousLinearMap.snd ℂ P Q) (g.comp (boundary_graphInclusion X)) h
  have hid : (ContinuousLinearMap.fst ℂ P Q).prod (ContinuousLinearMap.snd ℂ P Q) =
      ContinuousLinearMap.id ℂ (P × Q) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  simpa only [hid, ContinuousLinearMap.id_comp, boundary_betweenGraphCharts] using hn

/-- Inverse heads for changes between two complements use the same head inverse.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5. -/
theorem boundary_betweenGraphCharts_inverse_head (g : (P × R) ≃L[ℂ] P × Q) (X : P →L[ℂ] R)
    (h : IsUnit ((ContinuousLinearMap.fst ℂ P Q).comp
      (g.toContinuousLinearMap.comp (boundary_graphInclusion X)))) :
    (ContinuousLinearMap.fst ℂ P R).comp (g.symm.toContinuousLinearMap.comp
      (boundary_graphInclusion (boundary_betweenGraphCharts g.toContinuousLinearMap X))) =
      Ring.inverse ((ContinuousLinearMap.fst ℂ P Q).comp
        (g.toContinuousLinearMap.comp (boundary_graphInclusion X))) := by
  apply ContinuousLinearMap.ext
  intro v
  have hf := congrArg (fun f : P →L[ℂ] P × Q ↦ f v)
    (boundary_betweenGraphCharts_frame g.toContinuousLinearMap X h)
  have hh := congrArg (fun w : P × Q ↦ (g.symm w).1) hf
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, boundary_graphInclusion,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst'] using hh.symm

/-- The inverse marking recovers the original graph even with different complements.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5. -/
theorem boundary_betweenGraphCharts_inverse (g : (P × R) ≃L[ℂ] P × Q) (X : P →L[ℂ] R)
    (h : IsUnit ((ContinuousLinearMap.fst ℂ P Q).comp
      (g.toContinuousLinearMap.comp (boundary_graphInclusion X)))) :
    boundary_betweenGraphCharts g.symm.toContinuousLinearMap
      (boundary_betweenGraphCharts g.toContinuousLinearMap X) = X := by
  change boundary_frameGraph (ContinuousLinearMap.fst ℂ P R) (ContinuousLinearMap.snd ℂ P R)
    (g.symm.toContinuousLinearMap.comp (boundary_graphInclusion
      (boundary_betweenGraphCharts g.toContinuousLinearMap X))) = X
  rw [boundary_frameGraph, boundary_betweenGraphCharts_inverse_head g X h, Ring.inverse_inverse h]
  apply ContinuousLinearMap.ext
  intro v
  have hf := congrArg (fun f : P →L[ℂ] P × Q ↦ f
      (((ContinuousLinearMap.fst ℂ P Q).comp
        (g.toContinuousLinearMap.comp (boundary_graphInclusion X))) v))
    (boundary_betweenGraphCharts_frame g.toContinuousLinearMap X h)
  have hi := congrArg (fun f : P →L[ℂ] P ↦ f v)
    (Ring.inverse_mul_cancel _ h)
  change Ring.inverse ((ContinuousLinearMap.fst ℂ P Q).comp
    (g.toContinuousLinearMap.comp (boundary_graphInclusion X)))
      (((ContinuousLinearMap.fst ℂ P Q).comp
        (g.toContinuousLinearMap.comp (boundary_graphInclusion X))) v) = v at hi
  have hh := congrArg (fun w : P × Q ↦ (g.symm w).2) hf
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hi hh
  rw [hi] at hh
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, boundary_graphInclusion,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] using hh.symm

/-- Heterogeneous graph changes are analytic on the invertible-head locus.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5. -/
theorem boundary_betweenGraphCharts_analytic (g : (P × R) →L[ℂ] P × Q) (X : P →L[ℂ] R)
    (h : IsUnit ((ContinuousLinearMap.fst ℂ P Q).comp (g.comp (boundary_graphInclusion X)))) :
    AnalyticAt ℂ (boundary_betweenGraphCharts g) X := by
  change AnalyticAt ℂ (fun Y : P →L[ℂ] R ↦ boundary_frameGraph
    (ContinuousLinearMap.fst ℂ P Q) (ContinuousLinearMap.snd ℂ P Q)
    (g.comp (boundary_graphInclusion Y))) X
  exact boundary_frameGraph_analytic _ _
    ((((ContinuousLinearMap.compL ℂ P (P × R) (P × Q)) g).analyticAt _).comp
      (boundary_graphInclusion_analytic X)) h

/-- The head map for different complements is continuous in its graph coordinate. -/
theorem boundary_betweenGraphCharts_head_cont
    (a : (P × R) →L[ℂ] P × Q) (Y : P →L[ℂ] R) :
    ContinuousAt (fun Z ↦ (ContinuousLinearMap.fst ℂ P Q).comp
      (a.comp (boundary_graphInclusion Z))) Y := by
  exact ((((ContinuousLinearMap.compL ℂ P (P × Q) P)
    (ContinuousLinearMap.fst ℂ P Q)).analyticAt _).comp
    ((((ContinuousLinearMap.compL ℂ P (P × R) (P × Q)) a).analyticAt _).comp
      (boundary_graphInclusion_analytic Y))).continuousAt

/-- Both inverse identities and both analyticity assertions for distinct complements.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5. -/
theorem boundary_betweenGraphCharts_inverse_charts (g : (P × R) ≃L[ℂ] P × Q) (X : P →L[ℂ] R)
    (h : IsUnit ((ContinuousLinearMap.fst ℂ P Q).comp
      (g.toContinuousLinearMap.comp (boundary_graphInclusion X)))) :
    let χ := boundary_betweenGraphCharts g.toContinuousLinearMap
    let θ := boundary_betweenGraphCharts g.symm.toContinuousLinearMap
    AnalyticAt ℂ χ X ∧ AnalyticAt ℂ θ (χ X) ∧
      (θ ∘ χ) =ᶠ[𝓝 X] id ∧ (χ ∘ θ) =ᶠ[𝓝 (χ X)] id := by
  dsimp only
  have hi : IsUnit ((ContinuousLinearMap.fst ℂ P R).comp
      (g.symm.toContinuousLinearMap.comp (boundary_graphInclusion
        (boundary_betweenGraphCharts g.toContinuousLinearMap X)))) := by
    rw [boundary_betweenGraphCharts_inverse_head g X h]
    exact h.ringInverse
  refine ⟨boundary_betweenGraphCharts_analytic _ _ h,
    boundary_betweenGraphCharts_analytic _ _ hi, ?_, ?_⟩
  · filter_upwards [(boundary_betweenGraphCharts_head_cont g.toContinuousLinearMap X).eventually
      (Units.isOpen.mem_nhds h)] with Y hY
    exact boundary_betweenGraphCharts_inverse g Y hY
  · filter_upwards [(boundary_betweenGraphCharts_head_cont g.symm.toContinuousLinearMap
      (boundary_betweenGraphCharts g.toContinuousLinearMap X)).eventually
        (Units.isOpen.mem_nhds hi)] with Y hY
    exact boundary_betweenGraphCharts_inverse g.symm Y hY

#print axioms boundary_betweenGraphCharts_inverse_charts
#print axioms boundary_betweenGraphCharts_inverse
end HodgeLean.Foundations.Program
