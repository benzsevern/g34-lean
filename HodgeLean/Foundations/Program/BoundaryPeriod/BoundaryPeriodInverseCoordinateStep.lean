module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPeriodGraphCoordinates
public import HodgeLean.Foundations.Library.LinearAlgebra.FrameHeadInvertible
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPeriodCoordinateMaps
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryGraphInverseFunction

@[expose] public section

/-! # One-step inverse chart comparison with the literal period frame -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program

/-- Inverse target charts for the specified period-frame coordinates under
an arbitrary invertible marking. The source frame has its actual invertible
head in the retained splitting, and its transported range is the literal
target graph. The inverse coordinates are specified, rather than chosen.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5;
G34 v1.5, Theorem 6.2 and Proposition 8.5. -/
theorem boundary_period_inverse_coordinates_aux {n : ℕ} {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    (e : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) × Q)
    (b : ((Fin n → ℂ) →L[ℂ] Q) ≃L[ℂ] (Fin (n ^ 2) → ℂ))
    (H : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n ⊕ Fin n → ℂ))
    (s : (Fin n → ℂ) →L[ℂ] (Fin n ⊕ Fin n → ℂ))
    (τ : Fin (n ^ 2) → ℂ)
    (hhead : IsUnit ((ContinuousLinearMap.fst ℂ (Fin n → ℂ) Q).comp
      (e.toContinuousLinearMap.comp s)))
    (hplane : (LinearMap.range s.toLinearMap).map H.toLinearMap =
      LinearMap.range (boundary_standardPeriodFrame n τ).toLinearMap) :
    let χ := boundary_inversePeriodCoordinates e b H
    DifferentiableAt ℂ χ τ ∧
      ∃ θ : (Fin (n ^ 2) → ℂ) → Fin (n ^ 2) → ℂ,
        DifferentiableAt ℂ θ (χ τ) ∧
        (θ ∘ χ) =ᶠ[𝓝 τ] id ∧ (χ ∘ θ) =ᶠ[𝓝 (χ τ)] id := by
  let a := boundary_periodHomEquiv n
  let g := (((boundary_periodSplit n).symm.trans H.symm).trans e)
  let t := H.symm.toContinuousLinearMap.comp (boundary_standardPeriodFrame n τ)
  let p := (ContinuousLinearMap.fst ℂ (Fin n → ℂ) Q).comp e.toContinuousLinearMap
  have hr : LinearMap.range s.toLinearMap = LinearMap.range t.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hm : H (s v) ∈ LinearMap.range (boundary_standardPeriodFrame n τ).toLinearMap := by
        rw [← hplane]
        exact ⟨s v, ⟨v, rfl⟩, rfl⟩
      obtain ⟨w, hw⟩ := hm
      refine ⟨w, ?_⟩
      change H.symm (boundary_standardPeriodFrame n τ w) = s v
      rw [show boundary_standardPeriodFrame n τ w = H (s v) from hw]
      exact H.symm_apply_apply _
    · rintro _ ⟨v, rfl⟩
      have hm : boundary_standardPeriodFrame n τ v ∈
          (LinearMap.range s.toLinearMap).map H.toLinearMap := by
        rw [hplane]
        exact ⟨v, rfl⟩
      obtain ⟨w, ⟨z, hz⟩, hw⟩ := hm
      refine ⟨z, ?_⟩
      change s z = H.symm (boundary_standardPeriodFrame n τ v)
      rw [← hw, ← hz]
      exact (H.symm_apply_apply _).symm
  have ht : IsUnit (p.comp t) :=
    HodgeLean.Foundations.Library.frame_head_isUnit_of_range p t s hr.symm (by
      simpa only [p, ContinuousLinearMap.comp_assoc] using hhead)
  have hf : g.toContinuousLinearMap.comp (boundary_graphInclusion (a τ)) =
      e.toContinuousLinearMap.comp t := by
    have hh := boundary_periodSplit_frame n τ
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun f : (Fin n → ℂ) →L[ℂ] _ =>
      e (H.symm ((boundary_periodSplit n).symm (f v)))) hh
    simpa only [g, a, t, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hv.symm
  have hu : IsUnit ((ContinuousLinearMap.fst ℂ (Fin n → ℂ) Q).comp
      (g.toContinuousLinearMap.comp (boundary_graphInclusion (a τ)))) := by
    rw [hf, ← ContinuousLinearMap.comp_assoc]
    exact ht
  obtain ⟨hχ, hθ, hleft, hright⟩ := boundary_betweenGraphCharts_inverse_charts g (a τ) hu
  let f := boundary_betweenGraphCharts g.toContinuousLinearMap
  let q := boundary_betweenGraphCharts g.symm.toContinuousLinearMap
  have heq : boundary_inversePeriodCoordinates e b H = fun x => b (f (a x)) := by
    funext x
    exact boundary_inversePeriodCoordinates_graph e b H x
  dsimp only
  rw [heq]
  refine ⟨b.differentiableAt.comp τ (hχ.differentiableAt.comp τ a.differentiableAt),
    fun y => a.symm (q (b.symm y)), ?_, ?_, ?_⟩
  · have hd : DifferentiableAt ℂ q (b.symm (b (f (a τ)))) := by
      simpa only [b.symm_apply_apply] using hθ.differentiableAt
    exact a.symm.differentiableAt.comp _ (hd.comp _ b.symm.differentiableAt)
  · filter_upwards [a.continuousAt.eventually hleft] with x hx
    change a.symm (q (b.symm (b (f (a x))))) = x
    rw [b.symm_apply_apply]
    change q (f (a x)) = a x at hx
    rw [hx, a.symm_apply_apply]
  · have hh : ∀ᶠ y in 𝓝 (b (f (a τ))), f (q (b.symm y)) = b.symm y := by
      have hc : Tendsto b.symm (𝓝 (b (f (a τ)))) (𝓝 (f (a τ))) := by
        simpa only [b.symm_apply_apply] using (b.symm.continuousAt (x := b (f (a τ)))).tendsto
      exact hc.eventually hright
    filter_upwards [hh] with y hy
    change b (f (a (a.symm (q (b.symm y))))) = y
    rw [a.apply_symm_apply]
    exact (congrArg b hy).trans (b.apply_symm_apply y)

#print axioms boundary_period_inverse_coordinates_aux
end HodgeLean.Foundations.Program
