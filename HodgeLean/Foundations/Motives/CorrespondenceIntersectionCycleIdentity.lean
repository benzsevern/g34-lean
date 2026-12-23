module

public import HodgeLean.Foundations.Motives.CorrespondenceConeSupport

@[expose] public section

/-! # Identifying the literal Serre intersection cycle from its support and coefficients
-/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
universe u

/-- Support on the intersection components and the original Serre coefficients determine the cycle. -/
theorem intersection_cycle_eq_of_component_coefficients
    (Y : Scheme.{u}) [IsNoetherian Y] (u v : Y) (γ : AlgebraicCycle Y ℚ)
    (hcoeff : ∀ (w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme),
      closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
        irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme →
      γ ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) =
        (a3i_serreMult Y ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) u v : ℚ))
    (hsupport : ∀ y, γ y ≠ 0 → ∃ w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme,
      closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
        irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme ∧
      (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w = y) :
    γ = a3i_intersectPrime Y u v := by
  classical
  ext y
  rw [a3y_intersectPrime_apply Y u v y]
  split_ifs with hex
  · obtain ⟨w, hw, rfl⟩ := hex
    exact hcoeff w hw
  · by_contra hne
    exact hex (hsupport y hne)

end HodgeLean.Foundations.Motives
