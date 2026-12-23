module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

/-! # Regularity of continuous power coordinates -/
noncomputable section
open Set Topology Filter
namespace HodgeLean.Foundations.Library.Hurwitz

/-- A continuous root of a holomorphic function is differentiable wherever
that root is nonzero.
Source: the inverse derivative rule for the power map. -/
theorem differentiableAt_continuous_power_root {f : ℂ → ℂ} {x : ℂ} {n : ℕ}
    (hn : 0 < n) (hc : ContinuousAt f x) (hne : f x ≠ 0)
    (hp : DifferentiableAt ℂ (fun z ↦ f z ^ n) x) :
    DifferentiableAt ℂ f x := by
  have hder : HasDerivAt (fun z : ℂ ↦ z ^ n) ((n : ℂ) * f x ^ (n - 1)) (f x) :=
    hasDerivAt_pow n (f x)
  have hnd : (n : ℂ) * f x ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hne)
  exact (hder.of_comp_left hc hp.hasDerivAt hnd (Eventually.of_forall fun _ ↦ rfl)).differentiableAt

/-- An injective continuous power coordinate is analytic even at its zero.
Source: the inverse derivative rule away from zero and Riemann's removable
singularity theorem (`Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt`). -/
theorem analyticAt_continuous_power_coordinate {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hc : ContinuousOn f U) (hi : Set.InjOn f U)
    {n : ℕ} (hn : 0 < n)
    (hp : DifferentiableOn ℂ (fun z ↦ f z ^ n) U)
    {x : ℂ} (hx : x ∈ U) : AnalyticAt ℂ f x := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    _ (hc.continuousAt (hU.mem_nhds hx))
  have hzero : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := by
    by_cases hfx : f x = 0
    · filter_upwards [self_mem_nhdsWithin,
        (show ∀ᶠ z in 𝓝 x, z ∈ U from hU.mem_nhds hx).filter_mono nhdsWithin_le_nhds] with z hzx hz
      intro hz0
      exact hzx (hi hz hx (hz0.trans hfx.symm))
    · exact ((hc.continuousAt (hU.mem_nhds hx)).eventually_ne hfx).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [hzero, (show ∀ᶠ z in 𝓝 x, z ∈ U from hU.mem_nhds hx).filter_mono nhdsWithin_le_nhds] with z hz hzU
  exact differentiableAt_continuous_power_root hn
    (hc.continuousAt (hU.mem_nhds hzU)) hz (hp.differentiableAt (hU.mem_nhds hzU))

#print axioms differentiableAt_continuous_power_root
#print axioms analyticAt_continuous_power_coordinate
end HodgeLean.Foundations.Library.Hurwitz
