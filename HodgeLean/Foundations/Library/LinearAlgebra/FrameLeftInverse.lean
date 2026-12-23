module

public import HodgeLean.Foundations.Library.LinearAlgebra.ProjectionRank
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Continuous left inverses for frames near an injective frame -/

noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Library

/-- An injective frame at a point has a continuously varying left inverse
near that point. The inverse is obtained by normalizing one fixed left
inverse, so no varying basis choice enters the construction. -/
theorem continuous_frame_local_left_inverse
    {X E H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    (s : X → E →L[ℂ] H) (a : X) (hc : ContinuousAt s a)
    (hi : Function.Injective (s a)) :
    ∃ l : X → H →L[ℂ] E, ContinuousAt l a ∧
      ∀ᶠ x in 𝓝 a, (l x).comp (s x) = ContinuousLinearMap.id ℂ E := by
  obtain ⟨r, hr⟩ := (s a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let r' : H →L[ℂ] E := r.toContinuousLinearMap
  have hr' : r'.comp (s a) = 1 := by
    ext v
    exact LinearMap.congr_fun hr v
  let b : X → E →L[ℂ] E := fun x ↦ r'.comp (s x)
  have hb : ContinuousAt b a := continuousAt_const.clm_comp hc
  have hb0 : b a = 1 := hr'
  have hunit : IsUnit (b a) := hb0 ▸ isUnit_one
  have hunit0 := hunit
  obtain ⟨u, hu⟩ := hunit0
  have hinv : ContinuousAt (fun x ↦ Ring.inverse (b x)) a := by
    have hinv0 : ContinuousAt (Ring.inverse : (E →L[ℂ] E) → (E →L[ℂ] E)) (b a) := by
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact hinv0.comp hb
  refine ⟨fun x ↦ (Ring.inverse (b x)).comp r',
    hinv.clm_comp continuousAt_const, ?_⟩
  filter_upwards [hb.eventually (Units.isOpen.mem_nhds hunit)] with x hx
  change (Ring.inverse (b x)).comp (r'.comp (s x)) = _
  exact Ring.inverse_mul_cancel (b x) hx

#print axioms continuous_frame_local_left_inverse
end HodgeLean.Foundations.Library
