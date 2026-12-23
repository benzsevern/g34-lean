module

public import HodgeLean.Foundations.Program.G34Native.G34O1ThetaLocalFrameProofs

/-! Implication from the normalized graph periods to a holomorphic cubic frame with a
theta presentation. -/

@[expose] public noncomputable section

open HodgeLean.Papers Module
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34O1Theta

open BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4
local notation "PeriodModel" => Fin (4 ^ 2) → ℂ
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "Q" => weil_period_E (weil_period_diag 3 1)

/-- The normalized level-three formula and the original evaluation on the same graph frame.
Source: G34 v1.5 §2.1, TeX line 150, checked against source for the moduli context.
The theta formula uses the normalization in `graphCubeLocalFrame_exists_aux`. -/
theorem graphCubeLocalFrame_theta_exists (τ : PeriodBase) :
    ∃ (U : TopologicalSpace.Opens PeriodBase) (_ : τ ∈ U) (n : ℕ)
      (values : U × Cover → (Fin (n + 1) → ℂ)),
      ContMDiff (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover))
        𝓘(ℂ, Fin (n + 1) → ℂ) ω values ∧
      ∃ basis : ∀ p : U, Basis (Fin (n + 1)) ℂ
          (b5_sections Λ (filtration p.val) (graphPolarization_weightOne p.val) Q 3),
        (∀ p z i, values (p, z) i =
          graphPolarizationGauge p.val z ^ 3 *
            (basis p i).val (graphThetaCoordinates p.val z)) ∧
        ∃ e : Fin (n + 1) ≃ (Fin 8 → ZMod 3), GraphCubeThetaPresentation values basis e :=
  G34O1ThetaProofs.graphCubeLocalFrame_theta_exists_aux τ

example (τ : PeriodBase) :
    ∃ (U : TopologicalSpace.Opens PeriodBase) (_ : τ ∈ U) (n : ℕ), n + 1 = 3 ^ 8 := by
  obtain ⟨U, hτ, n, _, _, _, _, e, _⟩ := graphCubeLocalFrame_theta_exists τ
  refine ⟨U, hτ, n, ?_⟩
  simpa [Fintype.card_pi, ZMod.card] using Fintype.card_congr e

#print axioms graphCubeLocalFrame_theta_exists

end HodgeLean.Foundations.Program.G34Native.G34O1Theta
