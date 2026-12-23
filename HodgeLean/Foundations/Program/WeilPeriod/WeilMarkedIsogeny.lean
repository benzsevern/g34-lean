module

public import HodgeLean.Foundations.Program.UniversalFamilyB60cRoutes
public import HodgeLean.Papers.WeilTransferDefs

@[expose] public section

/-! Rational marked comparisons for Weil varieties of arbitrary dimension. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

/-- Realize a polarized, action-compatible rational Hodge marking by an isogeny.
The dimension and the discriminant do not enter this argument.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §1.2;
Mumford, Abelian Varieties, §18. -/
theorem weil_marked_isogeny {n : ℕ} (P Q : wtr_Variety n)
    (e : HQ Q.X 1 ≃ₗ[ℚ] HQ P.X 1)
    (hJ : ∀ x, e (Q.W.J x) = P.W.J (e x))
    (hF : (b60c_F Q).map (e.toLinearMap.baseChange ℂ) = b60c_F P)
    (hpol : exteriorPower.map 2 e.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf Q.X) Q.pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : P.X ⟶ Q.X,
      IsMonHom f ∧ ccm2_IsogenyOnPoints f ∧
      (∀ x, homPullback f 1 x = (N : ℚ) • e x) ∧
      (∀ x, homPullback f 1 (Q.W.J x) = P.W.J (homPullback f 1 x)) ∧
      homPullback f 2 Q.pol = ((N : ℚ) ^ 2) • P.pol := by
  have hhol : (complexHolomorphicH1 Q.X).map (e.toLinearMap.baseChange ℂ) ≤
      complexHolomorphicH1 P.X := by
    rw [← b60c_F_eq_holomorphic Q, ← b60c_F_eq_holomorphic P]
    exact hF.le
  obtain ⟨N, hN, f, hf, hfe⟩ := b60c_hom_of_holomorphic P.X Q.X e.toLinearMap hhol
  haveI : IsMonHom f := hf
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hb : Function.Bijective (homPullback f 1) := by
    constructor
    · intro x y h
      apply e.injective
      simp only [hfe, LinearMap.smul_apply, LinearEquiv.coe_coe] at h
      exact (smul_right_injective _ hNq) h
    · intro y
      refine ⟨e.symm ((N : ℚ)⁻¹ • y), ?_⟩
      rw [hfe, LinearMap.smul_apply, LinearEquiv.coe_coe, e.apply_symm_apply,
        smul_smul, mul_inv_cancel₀ hNq, one_smul]
  have hi := b60c_isogeny_of_equiv P.X Q.X f
    (LinearEquiv.ofBijective (homPullback f 1) hb) rfl
  refine ⟨N, hN, f, hf, hi, ?_, ?_, ?_⟩
  · intro x
    exact LinearMap.congr_fun hfe x
  · intro x
    simp only [hfe, LinearMap.smul_apply, LinearEquiv.coe_coe, hJ, map_smul]
  · let hTQ := torusCohomology_cupProductOf Q.X
    let hTP := torusCohomology_cupProductOf P.X
    rw [spec_homPullback_eq_cupWedgeEquiv f 2, LinearMap.comp_apply,
      LinearMap.comp_apply]
    change hTP.cupWedgeEquiv 2
      (exteriorPower.map 2 (homPullback f 1) (polarizationVec hTQ Q.pol)) = _
    rw [hfe, exteriorPower_map_smul, LinearMap.smul_apply, hpol, map_smul,
      polarizationVec, LinearEquiv.apply_symm_apply]

#print axioms weil_marked_isogeny

end HodgeLean.Foundations.Program
