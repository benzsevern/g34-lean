module

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodPolarizationDefs
public import HodgeLean.Foundations.Program.RelativeTorusThetaSectionsDefs

@[expose] public noncomputable section

open HodgeLean.Papers Module

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4
local notation "PeriodModel" => Fin (4 ^ 2) → ℂ
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "Q" => weil_period_E (weil_period_diag 3 1)

/-- The normalized periods, coordinates and transported basis of a local graph frame.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.1,
and the construction in `graphCubeLocalFrame_exists_aux`. -/
def GraphCubeThetaPresentation {U : TopologicalSpace.Opens PeriodBase} {n : ℕ}
    (values : U × Cover → (Fin (n + 1) → ℂ))
    (basis : ∀ p : U, Basis (Fin (n + 1)) ℂ
      (b5_sections Λ (filtration p.val) (graphPolarization_weightOne p.val) Q 3))
    (e : Fin (n + 1) ≃ (Fin 8 → ZMod 3)) : Prop :=
  ∃ (P : b2_NormalizedThetaPeriods (E := PeriodModel) latticeSystem filtration (fun _ ↦ Q) 8 U)
    (idx : Fin (n + 1) ≃ (∀ j, Fin (3 * P.degree j)))
    (θ : U × (Fin 8 → ℂ) → (Fin (n + 1) → ℂ))
    (coord : U × Cover → (Fin 8 → ℂ)) (multiplier : U × Cover → ℂ)
    (offset : U → (Fin 8 → ℂ))
    (S : U → Submodule ℂ ((Fin 8 → ℂ) → ℂ))
    (transport : ∀ p : U, S p ≃ₗ[ℂ]
      b5_sections Λ (filtration p.val) (graphPolarization_weightOne p.val) Q 3)
    (normalizedBasis : ∀ p : U, Basis (∀ j, Fin (3 * P.degree j)) ℂ (S p)),
    (∀ j, P.degree j = 1) ∧
    (∀ p q : U, ∀ v, P.marking p v = P.marking q v) ∧
    (∀ i j, (idx i j).val = (e i j).val) ∧
    (∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) ∧
    (∀ p : U × Cover,
      coord p = P.coord p.1 ((filtration p.1.val).mkQ (graphQuotientLift p.2)) - offset p.1) ∧
    (∀ p, multiplier p ≠ 0) ∧
    (∀ p f, f ∈ S p ↔ IsNormalizedThetaSection P.degree (P.omega p) f) ∧
    (∀ (p : U) (f : S p) z,
      graphPolarizationGauge p.val z ^ 3 *
        (transport p f).val (graphThetaCoordinates p.val z) =
          multiplier (p, z) * f.val (coord (p, z))) ∧
    (∀ p z a, (normalizedBasis p a).val z = b2_levelThreeTheta P.degree (P.omega p) z a) ∧
    (∀ p, basis p = ((normalizedBasis p).reindex idx.symm).map (transport p)) ∧
    (∀ p i, values p i = multiplier p * θ (p.1, coord p) i)

example {U : TopologicalSpace.Opens PeriodBase} {n : ℕ}
    {values : U × Cover → (Fin (n + 1) → ℂ)} {basis} {e} {p : U × Cover}
    (h : GraphCubeThetaPresentation values basis e) (i : Fin (n + 1)) :
    ∃ (z : Fin 8 → ℂ) (Ω : Matrix (Fin 8) (Fin 8) ℂ) (μ : ℂ),
      μ ≠ 0 ∧ ∃ (d : Fin 8 → ℕ) (a : ∀ j, Fin (3 * d j)),
        values p i = μ * b2_levelThreeTheta d Ω z a := by
  obtain ⟨P, idx, θ, coord, μ, _, _, _, _, _, _, _, hθ, _, hμ, _, _, _, _, hval⟩ := h
  exact ⟨coord p, P.omega p.1, μ p, hμ p, P.degree, idx i,
    (hval p i).trans (congrArg (μ p * ·) (hθ (p.1, coord p) i))⟩

#print axioms GraphCubeThetaPresentation

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
