module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryGraphTransitionAnalytic

@[expose] public section

/-! # Graph coordinates extracted from a holomorphic marked frame -/
noncomputable section
namespace HodgeLean.Foundations.Program
variable {B E P Q : Type*}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- Graph coordinates of a frame in a fixed splitting, using its actual
head inverse. No choice of coordinates depending discontinuously on the
parameter enters this expression.
Source: Griffiths--Harris, ch. 1, §5; G34 v1.5, Proposition 8.5. -/
def boundary_frameGraph (p : E →L[ℂ] P) (q : E →L[ℂ] Q)
    (s : P →L[ℂ] E) : P →L[ℂ] Q :=
  (q.comp s).comp (Ring.inverse (p.comp s))

/-- A holomorphic marked frame has holomorphic graph coordinates wherever
its head block is invertible.
Source: Griffiths--Harris, ch. 1, §5; Schmid (4.12). -/
theorem boundary_frameGraph_analytic (p : E →L[ℂ] P) (q : E →L[ℂ] Q)
    {s : B → P →L[ℂ] E} {u : B} (hs : AnalyticAt ℂ s u)
    (hu : IsUnit (p.comp (s u))) :
    AnalyticAt ℂ (fun v ↦ boundary_frameGraph p q (s v)) u := by
  have hp := (((ContinuousLinearMap.compL ℂ P E P) p).analyticAt _).comp hs
  have hq := (((ContinuousLinearMap.compL ℂ P E Q) q).analyticAt _).comp hs
  have hi : AnalyticAt ℂ (fun v ↦ Ring.inverse (p.comp (s v))) u :=
    (analyticOnNhd_inverse (𝕜 := ℂ) _ hu).comp
      (f := fun v : B ↦ p.comp (s v)) hp
  exact ((ContinuousLinearMap.compL ℂ P P Q).analyticAt_bilinear _).comp₂ hq hi

/-- Normalizing a frame in a retained splitting gives exactly the graph
inclusion of its extracted coordinate.
Source: Griffiths--Harris, ch. 1, §5; G34 v1.5, Proposition 8.5. -/
theorem boundary_frameGraph_normalized (p : E →L[ℂ] P) (q : E →L[ℂ] Q)
    (s : P →L[ℂ] E) (hu : IsUnit (p.comp s)) :
    (p.prod q).comp (s.comp (Ring.inverse (p.comp s))) =
      boundary_graphInclusion (boundary_frameGraph p q s) := by
  have hi := Ring.mul_inverse_cancel (p.comp s) hu
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · exact congrArg (fun f : P →L[ℂ] P ↦ f v) hi
  · rfl

/-- Head normalization changes the basis of the frame, preserving its
spanned plane. Thus the coordinate is attached to the supplied frame.
Source: Griffiths--Harris, ch. 1, §5, Grassmannian charts. -/
theorem boundary_frame_normalization_range (p : E →L[ℂ] P)
    (s : P →L[ℂ] E) (hu : IsUnit (p.comp s)) :
    LinearMap.range (s.comp (Ring.inverse (p.comp s))).toLinearMap =
      LinearMap.range s.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact ⟨Ring.inverse (p.comp s) v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨(p.comp s) v, ?_⟩
    have hi := congrArg (fun f : P →L[ℂ] P ↦ f v)
      (Ring.inverse_mul_cancel (p.comp s) hu)
    change Ring.inverse (p.comp s) ((p.comp s) v) = v at hi
    change s (Ring.inverse (p.comp s) ((p.comp s) v)) = s v
    rw [hi]

#print axioms boundary_frameGraph
#print axioms boundary_frameGraph_analytic
#print axioms boundary_frameGraph_normalized
#print axioms boundary_frame_normalization_range
end HodgeLean.Foundations.Program
