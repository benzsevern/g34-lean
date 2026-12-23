module

public import HodgeLean.Foundations.Program.G34Native.BoundaryRecordOnPositiveSlit
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryChartChainRule

@[expose] public section

/-! # Boundary record from local identities on a positive slit -/
noncomputable section
open Filter Topology Set
open scoped Matrix
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

/-- C5--C6: the chart derivative is tied to the actual chart function and
its invertibility comes from the retained linear chart equivalence.
The period derivative equation is obtained by the chain rule from the
local normal-form identity, and its limit is derived by the matrix adapter.
Source: G34 v1.5, Theorem 6.2 and Proposition 8.5. -/
def boundary_record_on_positive_slit_local_identity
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
    (e : (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ) ≃ₗ[ℂ] (Fin (4 ^ 2) → ℂ))
    (χ : (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ) → Fin (4 ^ 2) → ℂ)
    (hχ : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      HasFDerivAt (χ u) (e u).toContinuousLinearEquiv.toContinuousLinearMap (period u))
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
  apply boundary_record_on_positive_slit_normal_form F fiber W hW hW0 period han hdom hisog
    ι ε hε c hc F₀ hF₀ hTate chart ψ (hψ 0 hW0) A hA hA0 e
  intro u hu j
  exact boundary_chart_chain_rule period ψ u (han u hu).differentiableAt
    (hψ u hu.1).differentiableAt (2 * Real.pi * Complex.I) j (χ u)
    (e u).toContinuousLinearEquiv.toContinuousLinearMap (hχ u hu)
    (act u j) (A j u) (hact u hu j) (hid u hu j)

#print axioms boundary_record_on_positive_slit_local_identity
end HodgeLean.Foundations.Program
