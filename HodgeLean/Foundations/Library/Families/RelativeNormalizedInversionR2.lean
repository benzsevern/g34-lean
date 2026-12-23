module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationFibreFactorsDefs
import HodgeLean.Foundations.AutomorphyChernClass
import HodgeLean.Foundations.DivisorClassHodge
import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames
import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleSteps
import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOne
import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs

/-! # Appell–Humbert coordinates of the actual ample fibre lines -/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.AppellHumbert
open HodgeLean.Foundations.AutomorphyChernClass
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Hilbert

namespace HodgeLean.Foundations.Library.Families.RelativeNormalizedInversionR2

section Marked

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

private def periodIndex (u : MarkedUniformization X) : (Fin u.rank → ℤ) ≃ₗ[ℤ] u.lattice :=
  LinearEquiv.ofInjective _ (b52_lattice_injective _ u.filtration u.weightOne)

private theorem tensorPow_coordinates (u : MarkedUniformization X) {L : X.left.Modules}
    (hL : L.IsInvertible) {e : (Fin u.rank → ℤ) → (Fin u.dim → ℂ) → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (he0 : ∀ l z, e l z ≠ 0)
    (coords : HasCocycleCoordinates X L u e) (k : ℕ) :
    Nonempty (HasCocycleCoordinates X (L.tensorPow k) u (fun l z ↦ e l z ^ k)) := by
  induction k with
  | zero =>
    simpa only [Scheme.Modules.tensorPow_zero, pow_zero] using
      ComplexRosatiCocycleUnit.nonempty_hasCocycleCoordinates_unit u
  | succ k ih =>
    obtain ⟨powerCoords⟩ := ih
    have hp := HilbertCohomologyInputsProofs.isInvertible_tensorPow hL k
    obtain ⟨iso⟩ := ComplexRosatiCocycleSteps.nonempty_analytify_tensor_iso (X := X) hp hL
    simpa only [Scheme.Modules.tensorPow_succ, pow_succ, Pi.pow_apply] using
      ComplexRosatiCocycleSteps.hasCocycleCoordinates_of_analyticTensor u hp hL iso
        (fun l ↦ (he l).pow k) (fun l z ↦ pow_ne_zero k (he0 l z)) he he0 powerCoords coords

end Marked

private theorem chernForm_of_power_comparison {n : ℕ}
    (Λ : Submodule ℤ (Fin n → ℂ)) (a d : Λ → (Fin n → ℂ) → ℂ) (k : ℕ)
    (ha : ∀ l, Differentiable ℂ (a l)) (ha0 : ∀ l z, a l z ≠ 0)
    (hd : ∀ l, Differentiable ℂ (d l)) (hd0 : ∀ l z, d l z ≠ 0)
    (haCoc : ∀ l m z, a (l + m) z = a l (z + m) * a m z)
    (hdCoc : ∀ l m z, d (l + m) z = d l (z + m) * d m z)
    (g : (Fin n → ℂ) → ℂ) (hg : Continuous g) (hg0 : ∀ z, g z ≠ 0)
    (hcompare : ∀ (l : Λ) z, g (z + l) * a l z ^ k = d l z * g z)
    (l m : Λ) : chernForm (dc1_factorLog d) l m = (k : ℤ) * chernForm (dc1_factorLog a) l m := by
  obtain ⟨logg, hlogg, hloggCont⟩ := spec_exists_continuous_log (L := Λ) (fun _ ↦ g)
    (fun _ ↦ hg) (fun _ ↦ hg0)
  let f : Λ → (Fin n → ℂ) → ℂ := fun l z ↦
    (k : ℂ) * dc1_factorLog a l z + (logg 0 (z + l) - logg 0 z)
  have hf : ∀ l, Continuous (f l) := fun l ↦
    ((dc1_factorLog_spec Λ a ha ha0 l).1.continuous.const_mul _).add
      (((hloggCont 0).comp (continuous_id.add continuous_const)).sub (hloggCont 0))
  have hfExp (l : Λ) (z : Fin n → ℂ) :
      d l z = Complex.exp (2 * Real.pi * Complex.I * f l z) := by
    calc
      d l z = g (z + l) * a l z ^ k / g z := (eq_div_iff (hg0 z)).mpr (hcompare l z).symm
      _ = Complex.exp (2 * Real.pi * Complex.I * f l z) := by
        rw [hlogg 0 (z + l), hlogg 0 z, (dc1_factorLog_spec Λ a ha ha0 l).2 z,
          ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
        congr 1
        dsimp only [f]
        ring
  have hLogForm : logForm f 0 l m = (k : ℂ) * logForm (dc1_factorLog a) 0 l m := by
    simp only [logForm, f, zero_add]
    rw [add_comm (l : Fin n → ℂ) (m : Fin n → ℂ)]
    ring
  have hD := spec_chernForm_log_indep d (dc1_factorLog d) f
    (fun j ↦ (dc1_factorLog_spec Λ d hd hd0 j).2) hfExp
    (fun j ↦ (dc1_factorLog_spec Λ d hd hd0 j).1.continuous) hf
  have h := spec_logForm_eq_chernForm d f hdCoc hfExp hf 0 l m
  rw [hLogForm, spec_logForm_eq_chernForm a (dc1_factorLog a) haCoc
    (fun j ↦ (dc1_factorLog_spec Λ a ha ha0 j).2)
    (fun j ↦ (dc1_factorLog_spec Λ a ha ha0 j).1.continuous), ← hD] at h
  exact_mod_cast h.symm

section Marked

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

private theorem ample_cocycle_normalForm (u : MarkedUniformization X) {L : X.left.Modules}
    (hL : L.IsInvertible) (hAmp : IsAmpleBySections L X.hom) :
    ∃ (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ),
      b2_IsRiemannForm _ u.filtration Q ∧ (∀ l, ‖χ l‖ = 1) ∧
      Nonempty (HasCharacterFactorCoordinates X L u Q χ 1) := by
  obtain ⟨k, hk, N, presentation, hClosed⟩ := hAmp
  letI := hClosed
  have hPower := HilbertCohomologyInputsProofs.isInvertible_tensorPow hL k
  obtain ⟨e, he, he0, ⟨coords⟩⟩ := ComplexRosatiCocycleSteps.exists_hasCocycleCoordinates u hL
  obtain ⟨powCoords⟩ := tensorPow_coordinates u hL he he0 coords k
  obtain ⟨atlas, i, hi⟩ := u.exists_sectionAtlas presentation
  obtain ⟨lift, v, hlift, hv, hv0, hLift⟩ := bh8_chern_global_lift u.dim u.lattice atlas
  obtain ⟨d, hd, hd0, hdCoc, hFactor⟩ := exists_atlasFactor u.lattice atlas lift hlift v hv hv0 hLift
  obtain ⟨atlasCoords⟩ := u.hasCocycleCoordinates_of_sectionAtlas hPower presentation atlas i hi
    lift hlift v hv hv0 hLift d hFactor
  obtain ⟨g, hg, hg0, hcompare⟩ := ComplexRosatiCocycleSteps.exists_ratio_of_hasCocycleCoordinates
    u hPower (fun l ↦ (he l).pow k) (fun l z ↦ pow_ne_zero k (he0 l z))
    (fun l ↦ hd (u.latticePoint l)) (fun l ↦ hd0 (u.latticePoint l)) powCoords atlasCoords
  let index := periodIndex u
  have index_apply (l : Fin u.rank → ℤ) : index l = u.latticePoint l := rfl
  have index_coe (l : u.lattice) :
      b5_lattice (Fin u.rank → ℤ) u.filtration (index.symm l) = (l : Fin u.dim → ℂ) := by
    exact congrArg Subtype.val (index.apply_symm_apply l)
  let a : u.lattice → (Fin u.dim → ℂ) → ℂ := fun l ↦ e (index.symm l)
  have ha (l : u.lattice) : Differentiable ℂ (a l) := he _
  have ha0 (l : u.lattice) (z : Fin u.dim → ℂ) : a l z ≠ 0 := he0 _ _
  have haCoc (l m : u.lattice) (z : Fin u.dim → ℂ) :
      a (l + m) z = a l (z + m) * a m z := by
    simpa only [a, map_add, index_coe] using
      ComplexRosatiCocycleFrames.factor_cocycle hL he coords (index.symm l) (index.symm m) z
  have hRel (l : u.lattice) (z : Fin u.dim → ℂ) :
      g (z + l) * a l z ^ k = d l z * g z := by
    simpa only [a, index_coe, ← index_apply, index.apply_symm_apply, Pi.pow_apply] using
      hcompare (index.symm l) z
  obtain ⟨E, hE⟩ := spec_chernForm_biadditive a (dc1_factorLog a) haCoc
    (fun l ↦ (dc1_factorLog_spec u.lattice a ha ha0 l).2)
    (fun l ↦ (dc1_factorLog_spec u.lattice a ha ha0 l).1.continuous)
  obtain ⟨_, B, -, hBE, hB11, hBpos, hPeriod⟩ := u.atlasRiemannForm_pos atlas
  let scaled : (Fin u.dim → ℂ) →ₗ[ℝ] (Fin u.dim → ℂ) →ₗ[ℝ] ℝ := ((k : ℝ)⁻¹) • B
  have hScaled (l m : u.lattice) : scaled l m = (-E l m : ℤ) := by
    have hA := chernForm_atlasFactor u.lattice atlas lift hlift v hv hv0 hLift d hd hd0 hFactor l m
    rw [← hPeriod l m, ← hBE l m] at hA
    have hC := chernForm_of_power_comparison u.lattice a d k ha ha0 hd hd0 haCoc hdCoc
      g hg.continuous hg0 hRel l m
    rw [← hE l m] at hC
    rw [hC, Int.cast_mul, Int.cast_natCast] at hA
    have hCurvature : B l m = -((k : ℝ) * (E l m : ℝ)) := by linear_combination hA
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    change (k : ℝ)⁻¹ * B l m = ((-E l m : ℤ) : ℝ)
    push_cast
    calc
      _ = (k : ℝ)⁻¹ * (-((k : ℝ) * (E l m : ℝ))) := by rw [hCurvature]
      _ = _ := by
        rw [← mul_neg (k : ℝ) (E l m : ℝ), ← mul_assoc, inv_mul_cancel₀ hkR, one_mul]
  have hScaled11 : IsTypeOneOne (fun v w ↦ scaled v w) := by
    intro v w
    change (k : ℝ)⁻¹ * B (Complex.I • v) (Complex.I • w) = (k : ℝ)⁻¹ * B v w
    exact congrArg ((k : ℝ)⁻¹ * ·) (hB11 v w)
  have hScaledPos (v : Fin u.dim → ℂ) (hv0 : v ≠ 0) : 0 < scaled v (Complex.I • v) :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hk)) (hBpos v hv0)
  have hChern (l m : u.lattice) : chernForm (dc1_factorLog a) l m = -(-E) l m := by
    simpa only [AddMonoidHom.neg_apply, neg_neg] using (hE l m).symm
  obtain ⟨Q, c, g₁, hQ, hg₁, hg₁0, hNorm⟩ := u.exists_riemannForm_normalForm
    a ha ha0 haCoc (-E) scaled hScaled hScaled11 hScaledPos hChern
  obtain ⟨χ, g₂, hχ, hg₂, hg₂0, hUnitary⟩ := u.exists_unitary_character_coboundary c
  have hNorm' (l : Fin u.rank → ℤ) (z : Fin u.dim → ℂ) :
      e l z * g₁ (z + b5_lattice _ u.filtration l) / g₁ z =
        c l * b5_factor _ u.filtration u.weightOne Q l z := by
    simpa only [a, ← index_apply, index.symm_apply_apply] using hNorm l z
  obtain ⟨normalized⟩ := HasCocycleCoordinates.nonempty_twist L u e coords g₁ hg₁ hg₁0
  obtain ⟨unitary⟩ := HasCocycleCoordinates.nonempty_twist L u _ normalized g₂ hg₂ hg₂0
  have hEq : (fun l z ↦ e l z * g₁ (z + b5_lattice _ u.filtration l) / g₁ z *
      g₂ (z + b5_lattice _ u.filtration l) / g₂ z) = u.characterFactor Q χ 1 := by
    funext l z
    simp only [MarkedUniformization.characterFactor, one_nsmul, pow_one]
    rw [hNorm' l z, ← hUnitary l z]
    ring
  exact ⟨Q, χ, hQ, hχ, ⟨(HasCharacterFactorCoordinates.equivCocycle L u Q χ 1).symm
    (hEq ▸ unitary)⟩⟩

end Marked

/-- Recover the factor of each original fibre line by dividing the Chern form of the very ample
power by its exponent, then normalizing the original cocycle.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3
and Prop. 4.5.2 (checked against source). -/
public theorem fibreAppellHumbert : RelativePolarizationMarking.relativeAmpleLine_fibreAppellHumbert_target := by
  classical
  intro B M A q L hP hAmp
  letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
  letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
    fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
  intro u
  have hf (b : B) : ∃ (Q : LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
      (χ : AddChar (Fin (u b).rank → ℤ) ℂ),
      b2_IsRiemannForm _ (u b).filtration Q ∧ (∀ l, ‖χ l‖ = 1) ∧
      Nonempty (HasCharacterFactorCoordinates (b1_complexFiber A (q b)).total
        (RelativePolarizationMarking.fibreLine A L (q b)).module (u b) Q χ 1) := by
    let line := RelativePolarizationMarking.fibreLine A L (q b)
    have hLine : line.module.IsInvertible := ⟨fun x ↦ by
      obtain ⟨U, hx, ⟨frame⟩⟩ := line.trivial x
      exact ⟨U, hx, ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app line.module).symm ≪≫ frame⟩⟩⟩
    exact ample_cocycle_normalForm (u b) hLine (hAmp b)
  choose Q χ hQ hχ hc using hf
  exact ⟨Q, χ, hQ, hχ, hc⟩

#print axioms fibreAppellHumbert

end HodgeLean.Foundations.Library.Families.RelativeNormalizedInversionR2
