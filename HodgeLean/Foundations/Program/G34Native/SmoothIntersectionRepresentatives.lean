module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cLoopRepresentatives
public import HodgeLean.Foundations.Program.CurveJacobianRestTransverse

@[expose] public section

/-! # Transverse representatives for a specified period marking -/

set_option maxHeartbeats 400000
noncomputable section
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Any two integral homology classes have a transverse pair with their specified
periods. The second loop retains its period; no equality of its homology class
is asserted by the polygonal perturbation. -/
theorem period_marking_transverse_representatives
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (P : b6m_H1 T →ₗ[ℤ] b3_periodLattice ℂ T)
    (hP : ∀ γ : b3_SmoothLoop ℂ T,
      P (b6m_loopClass T γ) = b3_latticePeriod ℂ T γ)
    (a b : b6m_H1 T) :
    ∃ γ δ : b3_SmoothLoop ℂ T,
      b6m_loopClass T γ = a ∧ b3_Transverse ℂ γ δ ∧
      b3_latticePeriod ℂ T γ = P a ∧ b3_latticePeriod ℂ T δ = P b := by
  obtain ⟨γ, rfl⟩ := b6m_smooth_loopClass_surjective T a
  obtain ⟨δ₀, rfl⟩ := b6m_smooth_loopClass_surjective T b
  obtain ⟨δ, htr, hδ⟩ := b3Rest_exists_transverse (by simp) γ δ₀
  refine ⟨γ, δ, rfl, htr, (hP γ).symm, ?_⟩
  exact (Subtype.ext hδ).trans (hP δ₀).symm

/-- The specified bilinear pairing on any two integral homology classes is
computed by a transverse pair with those periods. -/
theorem period_pairing_eq_transverse_intersection
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (P : b6m_H1 T →ₗ[ℤ] b3_periodLattice ℂ T)
    (hP : ∀ γ : b3_SmoothLoop ℂ T,
      P (b6m_loopClass T γ) = b3_latticePeriod ℂ T γ)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ T))
    (hQ : b3_IsIntersectionForm ℂ Q) (a b : b6m_H1 T) :
    ∃ γ δ : b3_SmoothLoop ℂ T,
      b6m_loopClass T γ = a ∧ b3_Transverse ℂ γ δ ∧
      b3_latticePeriod ℂ T δ = P b ∧
      Q (P a) (P b) = b3_intersection ℂ γ δ := by
  obtain ⟨γ, δ, hγ, htr, hPa, hPb⟩ :=
    period_marking_transverse_representatives P hP a b
  exact ⟨γ, δ, hγ, htr, hPb, by rw [← hPa, ← hPb]; exact hQ γ δ htr⟩

end HodgeLean.Foundations.Program.G34Native
