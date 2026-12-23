module

public import HodgeLean.Foundations.Library.Families.RelativeFibreExpPullbackChartProofs

/-! # Pullback of an ambient analytic vertical chart

An analytic vertical map with identity vertical derivative at the centre gives a
base-preserving chart over a smaller window in the continuous parameter space.
Its source lies in the given comparison neighborhood in the coordinates of the
centered étale sheet.
-/

public noncomputable section

open TopologicalSpace

namespace HodgeLean.Foundations.Library.Families.RelativeFibreExpPullbackChart

/-- Over a smaller base window, the map `(b, v) ↦ (b, Φ (c b, v))` gives a chart on
an open source containing every zero vector and contained in the comparison window.
Its inverse preserves the base coordinate on the target.
Source: Relative exponential charts along the zero section, §2, unit 4. -/
theorem exists_pullback_chart_of_analytic_vertical_map
    {B : Type} [TopologicalSpace B] {m r : ℕ}
    (c : B → (Fin m → ℂ)) (hc : Continuous c) (b₀ : B)
    (Φ : (Fin m → ℂ) × (Fin r → ℂ) → (Fin r → ℂ))
    (hΦ : AnalyticAt ℂ Φ (c b₀, 0))
    (hvertical : HasFDerivAt (fun v ↦ Φ (c b₀, v))
      (ContinuousLinearMap.id ℂ (Fin r → ℂ)) 0)
    (W : Set (B × (Fin r → ℂ))) (hW : IsOpen W) (h₀ : (b₀, 0) ∈ W) :
    ∃ (U : Opens B) (_ : b₀ ∈ U)
      (e : OpenPartialHomeomorph (U × (Fin r → ℂ)) (U × (Fin r → ℂ))),
      (∀ b : U, (b, 0) ∈ e.source) ∧
      (∀ z ∈ e.source, ((z.1 : B), z.2) ∈ W) ∧
      Set.EqOn (fun z : U × (Fin r → ℂ) ↦ (z.1, Φ (c z.1, z.2))) e e.source ∧
      (∀ z ∈ e.target, (e.symm z).1 = z.1) :=
  exists_pullback_chart_of_analytic_vertical_map_aux c hc b₀ Φ hΦ hvertical W hW h₀

#print axioms exists_pullback_chart_of_analytic_vertical_map

end HodgeLean.Foundations.Library.Families.RelativeFibreExpPullbackChart
