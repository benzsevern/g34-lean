module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalLinear

@[expose] public section

/-! Final assembly statements with open auxiliary bodies. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
namespace HodgeLean.Foundations.Program

theorem cqa_surface_coordinates_core (E : Over (Spec ↧ℂ)) [GrpObj E] [IsCommMonObj E]
    [IsIntegral E.left] [Smooth E.hom] [IsProjective E.hom] (hE : TopologicalSpace.dim E.left = 1)
    (ρ : E ⟶ E) [IsMonHom ρ] (hρ : 𝟙 E * ρ * (ρ ≫ ρ) = 1)
    (WY : letI := (finiteBetti_abelian (E ⊗ E)).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure (E ⊗ E)) 3)
    (hWY : letI := (finiteBetti_abelian (E ⊗ E)).finite 1; WY.IsWeilType)
    (hJ : WY.J = cp_weilOperator (E ⊗ E) (cp_conjAut E ρ))
    (hkWY : 2 * Module.finrank ℂ ↥(WY.Vs ⊓ (abelianWeightOneHodgeStructure (E ⊗ E)).H (1, 0)) = 2)
    (y : HQ (E ⊗ E) 2) (hy : y ∈ cqa_weilAt (E ⊗ E) WY hWY 2 hkWY) (hy0 : y ≠ 0) :
    ∃ (w : ℂ ⊗[ℚ] HQ (E ⊗ E) 2) (a : ℂ),
      w ∈ cq9_line (E ⊗ E) WY.Vs ∧ w ≠ 0 ∧ a ≠ 0 ∧
      (1 ⊗ₜ[ℚ] y) = a • w + conj a • (HodgeBlocks.sigmaQ (HQ (E ⊗ E) 2) w) ∧
      (1 ⊗ₜ[ℚ] homPullback (cq8_surfaceEnd2 E ρ) 2 y) =
        (((1 + cp_zeta) ^ 2) * a) • w +
          conj (((1 + cp_zeta) ^ 2) * a) • (HodgeBlocks.sigmaQ (HQ (E ⊗ E) 2) w) := by
  letI := (finiteBetti_abelian (E ⊗ E)).finite 1
  let k := Module.finrank ℂ ↥(WY.Vs ⊓
      (abelianWeightOneHodgeStructure (E ⊗ E)).H (1, 0))
  change 2 * k = 2 at hkWY
  change y ∈ Submodule.map (HQ.castEquiv (E ⊗ E) hkWY).toLinearMap
    (Submodule.map ((HQ.castEquiv (E ⊗ E) (two_mul k).symm).toLinearMap ∘ₗ
      (cupProductOf (E ⊗ E)).cupWedgeMap (k + k))
      (Submodule.comap (HodgeBlocks.complexifyWedge (k + k))
        ((LinearMap.range (exteriorPower.map (k + k) WY.Vs.subtype) ⊔
          LinearMap.range (exteriorPower.map (k + k) WY.Vsbar.subtype)).restrictScalars ℚ))) at hy
  clear_value k
  have hk : k = 1 := by omega
  subst k
  rcases hy with ⟨y₀, hy₀, rfl⟩
  rcases hy₀ with ⟨v, hv, hvy⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, HQ.castEquiv_apply_self] at hvy
  subst y₀
  simp only [LinearEquiv.coe_coe, HQ.castEquiv_apply_self] at hy0 ⊢
  change HodgeBlocks.complexifyWedge 2 v ∈
    LinearMap.range (exteriorPower.map 2 WY.Vs.subtype) ⊔
      LinearMap.range (exteriorPower.map 2 WY.Vsbar.subtype) at hv
  obtain ⟨x, hx, z, hz, hsum⟩ := Submodule.mem_sup.mp hv
  let e := cqa_cupEquivC (E ⊗ E) 2
  have hsum' : (1 : ℂ) ⊗ₜ[ℚ] (cupProductOf (E ⊗ E)).cupWedgeMap 2 v = e x + e z := by
    rw [← cqa_cupEquivC_complexify, ← hsum, map_add]
  have hxe : (homPullback (cq8_surfaceEnd2 E ρ) 2).baseChange ℂ (e x) =
      (1 + cp_zeta) ^ 2 • e x := by
    rw [cqa_cupEquivC_natural_two, cq8_surfaceEnd2_Vs E hE ρ hρ WY hJ x hx, map_smul]
  have hze : (homPullback (cq8_surfaceEnd2 E ρ) 2).baseChange ℂ (e z) =
      conj ((1 + cp_zeta) ^ 2) • e z := by
    rw [cqa_cupEquivC_natural_two, cq8_surfaceEnd2_Vsbar E hE ρ hρ WY hJ z hz, map_smul]
  have hb : (1 + cp_zeta) ^ 2 ≠ conj ((1 + cp_zeta) ^ 2) := by
    have him : cp_zeta.im ≠ 0 := by
      simp only [cp_zeta, Complex.div_ofNat_im, Complex.add_im, Complex.neg_im,
        Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re]
      have h : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      intro hzero
      linarith
    have hsq : (1 + cp_zeta) ^ 2 = cp_zeta := by linear_combination cp_zeta_sq_add
    rw [hsq]
    intro h
    apply him
    have hh := congrArg Complex.im h
    simp only [Complex.conj_im] at hh
    linarith
  have hconj := cqa_conjugate_eigenparts
    (homPullback (cq8_surfaceEnd2 E ρ) 2) _ hb _ _ _ hxe hze hsum'
  have hw : e x ∈ cq9_line (E ⊗ E) WY.Vs := by
    rw [← cqa_line_two, ← cqa_cupEquivC_range]
    exact Submodule.mem_map_of_mem hx
  have hw0 : e x ≠ 0 := by
    intro he0
    have hz0 : e z = 0 := by rw [← hconj, he0, map_zero]
    have hzero : (1 : ℂ) ⊗ₜ[ℚ] (cupProductOf (E ⊗ E)).cupWedgeMap 2 v = 0 := by
      rw [hsum', he0, hz0, add_zero]
    apply hy0
    exact HodgeBlocks.complexify_injective (hzero.trans (map_zero _).symm)
  refine ⟨e x, 1, hw, hw0, one_ne_zero, ?_, ?_⟩
  · change (1 : ℂ) ⊗ₜ[ℚ] (cupProductOf (E ⊗ E)).cupWedgeMap 2 v = _
    simpa only [one_smul, map_one, hconj] using hsum'
  · change (1 : ℂ) ⊗ₜ[ℚ] homPullback (cq8_surfaceEnd2 E ρ) 2
      ((cupProductOf (E ⊗ E)).cupWedgeMap 2 v) = _
    have ht := congrArg ((homPullback (cq8_surfaceEnd2 E ρ) 2).baseChange ℂ) hsum'
    rw [LinearMap.baseChange_tmul, map_add, hxe, hze, ← hconj] at ht
    simpa only [mul_one] using ht

end HodgeLean.Foundations.Program
