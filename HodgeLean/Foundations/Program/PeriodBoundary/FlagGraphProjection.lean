module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoChart

@[expose] public section


noncomputable section
open Topology
namespace HodgeLean.Foundations.Program

/-- A family of orthogonal projections gives continuous oblique projections
where its ranges are complementary to a fixed subspace. -/
theorem flag_graph_continuous_oblique
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (W : X → Submodule ℂ E) (U : Set X)
    (hP : ContinuousOn (fun x ↦ (W x).starProjection) U)
    (K : Submodule ℂ E) (hK : ∀ x ∈ U, IsCompl (W x) K) :
    ∃ T : X → (E →L[ℂ] E), ContinuousOn T U ∧
      ∀ x (hx : x ∈ U), T x = ((W x).projection K (hK x hx)).toContinuousLinearMap := by
  let P := fun x ↦ (W x).starProjection
  let T := fun x ↦ P x * Ring.inverse (PeriodDomainGeometryGeo_complOp K (P x)) *
    ((1 : E →L[ℂ] E) - K.starProjection)
  refine ⟨T, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu⟩ := (PeriodDomainGeometryGeo_isCompl_iff_isUnit (W x) K).mp (hK x hx)
    have hi : ContinuousAt Ring.inverse (PeriodDomainGeometryGeo_complOp K (P x)) := by
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact ((hP x hx).mul (hi.comp_continuousWithinAt (f := fun x : X ↦ PeriodDomainGeometryGeo_complOp K (P x))
      ((PeriodDomainGeometryGeo_continuous_complOp K).comp_continuousOn hP x hx))).mul continuousWithinAt_const
  · intro x hx
    ext v
    exact (PeriodDomainGeometryGeo_projection_eq (hK x hx) v).symm

#print axioms flag_graph_continuous_oblique
end HodgeLean.Foundations.Program
