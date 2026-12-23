module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryAstCara

@[expose] public section

noncomputable section

open Module Set Topology
open scoped TensorProduct ComplexConjugate ENNReal UpperHalfPlane

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- The weight-one Siegel coordinate has speed at most twice the
Griffiths--Schmid speed along an admissible curve.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §§3 and 8; Kobayashi,
*Hyperbolic Complex Spaces* (1998), §4.1. -/
theorem PeriodDomainGeometryScaf_siegelFun_speed_le
    (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)
    (hQ : ∀ x y, Q x y = -Q y x) (γ : ℝ → d1b_Flag V)
    (hγ : d1b_IsAdmissible 1 Q f γ)
    (hS₀ : e1bor_IsSiegelPoint Q (γ 0 1))
    (hS₁ : e1bor_IsSiegelPoint Q (γ 1 1)) :
    e1bor_caraDist hQ hS₀ hS₁ ≤
      ENNReal.ofReal (2 * ∫ t in (0 : ℝ)..1, d1b_curveSpeed 1 Q γ t) := by
  have hS : ∀ t ∈ Icc (0 : ℝ) 1, e1bor_IsSiegelPoint Q (γ t 1) := fun t ht ↦
    PeriodDomainGeometryAst_siegelPoint_transport (hγ.1 0 (by simp)) (hγ.1 t ht) hS₀
  unfold e1bor_caraDist
  refine iSup_le fun L ↦ iSup_le fun hL ↦ iSup_le fun v ↦
    iSup_le fun hv ↦ iSup_le fun hvL ↦ ?_
  let c : ℝ → ℂ := fun t ↦ PeriodDomainGeometryAst_siegelScalar Q (γ t 1) L v
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      c t = (e1bor_siegelFun hQ (hS t ht) hL hv hvL : ℂ) :=
    PeriodDomainGeometryAst_siegelScalar_eq hQ (hS t ht) hL hv hvL
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (c t).im := by
    intro t ht
    rw [heq t ht]
    exact (e1bor_siegelFun hQ (hS t ht) hL hv hvL).im_pos
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c
      (derivWithin c (Icc 0 1) t) (Icc 0 1) t := by
    intro t ht
    exact (PeriodDomainGeometryAst_siegelFun_deriv hγ hL v ht (hS t ht)).differentiableWithinAt.hasDerivWithinAt
  have hle : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin c (Icc 0 1) t‖ / (c t).im ≤ 2 * d1b_curveSpeed 1 Q γ t := by
    intro t ht
    rw [(PeriodDomainGeometryAst_siegelFun_deriv hγ hL v ht (hS t ht)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht), heq t ht]
    exact PeriodDomainGeometryAst_siegelVariation_bound hQ (hγ.1 t ht) (hS t ht) hL hv hvL
      (PeriodDomainGeometryAst_velocity_mem hγ ht)
  have hint : ContinuousOn (fun t ↦ 2 * d1b_curveSpeed 1 Q γ t) (Icc 0 1) :=
    (PeriodDomainGeometryGeo_continuousOn_curveSpeed hγ).const_mul 2
  have h := PeriodDomainGeometryAst_poincare_le_integral c (derivWithin c (Icc 0 1))
    (fun t ↦ 2 * d1b_curveSpeed 1 Q γ t) hpos hd hint hle
  have h0 : (⟨c 0, hpos 0 (by simp)⟩ : ℍ) = e1bor_siegelFun hQ hS₀ hL hv hvL := by
    apply UpperHalfPlane.ext
    exact heq 0 (by simp)
  have h1 : (⟨c 1, hpos 1 (by simp)⟩ : ℍ) = e1bor_siegelFun hQ hS₁ hL hv hvL := by
    apply UpperHalfPlane.ext
    exact heq 1 (by simp)
  simpa only [h0, h1, intervalIntegral.integral_const_mul] using h

/-- Infimum form of the weight-one metric comparison.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9; Kobayashi,
*Hyperbolic Complex Spaces* (1998), §4.1. -/
theorem PeriodDomainGeometryScaf_caraDist_infimum
    (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ) {G₁ G₂ : d1b_Flag V}
    (hQ : ∀ x y, Q x y = -Q y x)
    (h₁ : G₁ ∈ d1_PeriodDomain 1 Q f) (h₂ : G₂ ∈ d1_PeriodDomain 1 Q f)
    (hS₁ : e1bor_IsSiegelPoint Q (G₁ 1)) (hS₂ : e1bor_IsSiegelPoint Q (G₂ 1)) :
    e1bor_caraDist hQ hS₁ hS₂ ≤ 2 * d1b_dist 1 Q f G₁ G₂ := by
  rw [d1b_dist, ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
  refine le_iInf fun γ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
  refine le_iInf fun hγ ↦ ?_
  obtain ⟨hγad, hγ0, hγ1⟩ := hγ
  have hS₀' : e1bor_IsSiegelPoint Q (γ 0 1) := hγ0.symm ▸ hS₁
  have hS₁' : e1bor_IsSiegelPoint Q (γ 1 1) := hγ1.symm ▸ hS₂
  have h := PeriodDomainGeometryScaf_siegelFun_speed_le Q f hQ γ hγad hS₀' hS₁'
  simpa only [hγ0, hγ1, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] using h

end HodgeLean.Foundations.Program
