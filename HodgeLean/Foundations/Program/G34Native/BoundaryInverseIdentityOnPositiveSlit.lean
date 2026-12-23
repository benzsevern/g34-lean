module

public import HodgeLean.Foundations.Program.G34Native.BoundaryLocalIdentityOnPositiveSlit
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryInverseChartDerivative

@[expose] public section

/-! # Target matrices from inverse period charts on a positive slit -/
noncomputable section
open Filter Topology Set
open scoped Matrix
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

/-- C5--C6 with actual inverse charts: both changes of coordinates are
constructed. The target equivalence is the derivative of `χ`, with inverse
the derivative of `θ`, and the source change is the logarithmic scaling.
Source: G34 v1.5, Theorem 6.2 and Proposition 8.5. -/
def boundary_record_on_positive_slit_inverse_identity
    (F : wtr_UniversalFamily 4 1) {S : Type} (fiber : S → wtr_Variety 4)
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (hW0 : (0 : Fin 17 → ℂ) ∈ W)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (han : AnalyticOnNhd ℂ period (W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))))
    (hdom : MapsTo period (W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)))
      (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)))
    (hisog : ∀ u (hu : u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))),
      ∃ s, wtr_KIsog (fiber s) (F.univ ⟨period u, hdom hu⟩))
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (c : Fin 17 → ℕ) (hc : ∀ j, 0 < c j)
    (F₀ : Submodule ℂ (Fin 4 ⊕ Fin 4 → ℂ)) (hF₀ : Module.finrank ℂ F₀ = 4)
    (hTate : F₀ ⊓ LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog ι ε c j)) = ⊥)
    (chart : (F₀ →ₗ[ℂ] (Fin 4 ⊕ Fin 4 → ℂ) ⧸ F₀) ≃ₗ[ℂ] (Fin (4 ^ 2) → ℂ))
    (ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ) (hψ : AnalyticOnNhd ℂ ψ W)
    (A : Fin 17 → (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hA : ∀ j, ContinuousAt (A j) 0)
    (hA0 : ∀ j, A j 0 = chart (g34b_tangentMap (g34b_Mlog ι ε c) F₀
      (Pi.single j 1)))
    (χ θ : (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ) → Fin (4 ^ 2) → ℂ)
    (hχ : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), DifferentiableAt ℂ (χ u) (period u))
    (hθ : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      DifferentiableAt ℂ (θ u) (χ u (period u)))
    (hleft : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      ((θ u) ∘ (χ u)) =ᶠ[𝓝 (period u)] id)
    (hright : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      ((χ u) ∘ (θ u)) =ᶠ[𝓝 (χ u (period u))] id)
    (act : (Fin 17 → ℂ) → Fin 17 → ℂ × (Fin (4 ^ 2) → ℂ) → Fin (4 ^ 2) → ℂ)
    (hact : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), ∀ j,
      HasFDerivAt (act u j)
        ((ContinuousLinearMap.fst ℂ ℂ (Fin (4 ^ 2) → ℂ)).smulRight (A j u) +
          ContinuousLinearMap.snd ℂ ℂ (Fin (4 ^ 2) → ℂ)) (0, ψ u))
    (hid : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), ∀ j,
      (fun s ↦ χ u (period (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))
        =ᶠ[𝓝 0] (fun s ↦ act u j
          (s, ψ (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))) :
    g34b_BoundaryPeriodMap F fiber := by
  classical
  let V := W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))
  have hex := fun u (hu : u ∈ V) ↦ boundary_inverse_chart_derivative (χ u) (θ u)
    (period u) (hχ u hu) (hθ u hu) (hleft u hu) (hright u hu)
  let e : (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ) ≃ₗ[ℂ] (Fin (4 ^ 2) → ℂ) :=
    fun u ↦ if hu : u ∈ V then Classical.choose (hex u hu) else LinearEquiv.refl ℂ _
  apply boundary_record_on_positive_slit_local_identity F fiber W hW hW0 period han hdom hisog
    ι ε hε c hc F₀ hF₀ hTate chart ψ hψ A hA hA0 e χ ?_ act hact hid
  intro u hu
  have he : (e u).toLinearMap = (fderiv ℂ (χ u) (period u)).toLinearMap := by
    dsimp only [e]
    rw [dif_pos hu]
    exact (Classical.choose_spec (hex u hu)).1
  have he' : (e u).toContinuousLinearEquiv.toContinuousLinearMap =
      fderiv ℂ (χ u) (period u) := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun f : (Fin (4 ^ 2) → ℂ) →ₗ[ℂ] (Fin (4 ^ 2) → ℂ) ↦ f v) he
  rw [he']
  exact (hχ u hu).hasFDerivAt

#print axioms boundary_record_on_positive_slit_inverse_identity
end HodgeLean.Foundations.Program
