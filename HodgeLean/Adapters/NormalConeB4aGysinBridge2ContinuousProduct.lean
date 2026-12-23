module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Reformulated bridge of A3-B4a: products with a merely continuous factor

The product of a function continuous at `a` with a function differentiable at `a` and vanishing
there is differentiable at `a`, with derivative the value of the first factor times the derivative
of the second. Source: Dieudonné, *Foundations of Modern Analysis*, (8.1.1) and (8.3.1). -/

noncomputable section
namespace HodgeLean.Adapters
open Topology Filter Asymptotics

/-- Products with a merely continuous factor. -/
theorem a3b4g_hasFDerivAt_mul_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {φ ψ : E → ℂ} {a : E} {L : E →L[ℂ] ℂ} (hφ : ContinuousAt φ a)
    (hψ : HasFDerivAt ψ L a) (hψ0 : ψ a = 0) :
    HasFDerivAt (fun u => φ u * ψ u) (φ a • L) a := by
  have h1 : (fun u => φ u - φ a) =o[𝓝 a] (fun _ => (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    exact tendsto_sub_nhds_zero_iff.mpr hφ
  have h2 : (fun u => ψ u) =O[𝓝 a] (fun u => ‖u - a‖) := by
    have := hψ.isBigO_sub
    simp only [hψ0, sub_zero] at this
    exact this.norm_right
  have h3 : (fun u => (φ u - φ a) * ψ u) =o[𝓝 a] (fun u => u - a) := by
    have := h1.mul_isBigO h2
    simp only [one_mul] at this
    exact this.of_norm_right
  have h4 : HasFDerivAt (fun u => (φ u - φ a) * ψ u) (0 : E →L[ℂ] ℂ) a := by
    rw [hasFDerivAt_iff_isLittleO]
    simpa [hψ0] using h3
  have h5 := (hψ.const_mul (φ a)).add h4
  rw [add_zero] at h5
  convert h5 using 1
  funext u
  simp only [Pi.add_apply]
  ring

end HodgeLean.Adapters
