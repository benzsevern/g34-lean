module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryAstCurv

@[expose] public section

noncomputable section

open Module Set Topology Laplacian
open scoped TensorProduct ComplexConjugate ENNReal UpperHalfPlane

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- A uniform positive horizontal curvature constant for the period domain.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9; Carlson--Müller-Stach--Peters,
*Period Mappings and Period Domains*, 2nd ed., §13.1. -/
theorem PeriodDomainGeometryScaf_laplacian_log_speed
    (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Φ : ℂ → d1b_Flag V) (U : Set ℂ), IsOpen U →
      (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U) →
      d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) U →
      (∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) →
      ∀ z ∈ U, 0 < d1b_speedSq n Q Φ z →
        c * d1b_speedSq n Q Φ z ≤
          Δ (fun w ↦ Real.log (d1b_speedSq n Q Φ w)) z := by
  obtain ⟨c, hc, hcomm⟩ := PeriodDomainGeometryAst_uniform_commutator n Q f
  refine ⟨c, hc, fun Φ U hU hhol hhor hD z hz hpos ↦ ?_⟩
  have hX := (PeriodDomainGeometryGeo_horizontal_iff_tangent Φ hU hhol hD).mp hhor z hz
  have hbound := hcomm (Φ z) (hD z hz) (d1b_tangent Q Φ z) hX
  have hlocal := PeriodDomainGeometryAst_log_speed_commutator Φ hU hhol hhor hD hz hpos
  apply le_trans _ hlocal
  apply (le_div_iff₀ hpos).mpr
  change c * d1b_speedSq n Q Φ z * d1b_speedSq n Q Φ z ≤ _
  simpa only [d1b_speedSq, pow_two, mul_assoc] using hbound

end HodgeLean.Foundations.Program
