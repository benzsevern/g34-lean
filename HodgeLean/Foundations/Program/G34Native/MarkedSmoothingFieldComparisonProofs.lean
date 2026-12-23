module

public import HodgeLean.Foundations.Program.G34Native.MarkedInteriorSmoothingDefs
public import HodgeLean.Foundations.Program.G34Native.BoundaryUniversalFamily
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicRepresentation
public import HodgeLean.Foundations.Program.WeilPeriod.WeilRationalPeriod
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedIsogeny
public import HodgeLean.Papers.G34Boundary
import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPeriodIsogeny

@[expose] public section

noncomputable section
open scoped TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

theorem weil_isogeny_at_marked_period_aux
    (m : ℕ) (q : ℚ) (hq : 0 < q) (P : wtr_Variety (m + 1))
    (υ τ : wtr_Domain (m + 1))
    (e₀ : HQ (weil_period_fibre m q hq υ).X 1 ≃ₗ[ℚ] HQ P.X 1)
    (hJ : ∀ x, e₀ ((weil_period_fibre m q hq υ).W.J x) = P.W.J (e₀ x))
    (hpol : exteriorPower.map 2 e₀.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq υ).X)
        (weil_period_fibre m q hq υ).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol)
    (hframe : (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) τ)).map
      ((e₀.toLinearMap.baseChange ℂ) ∘ₗ (weil_period_homologyEquiv m q hq υ).toLinearMap) =
        b60c_F P) :
    wtr_KIsog P (weil_period_fibre m q hq τ) := by
  let e := (weil_period_fibreMarking m q hq τ υ).trans e₀
  refine boundary_isogeny_at_marked_period P (weil_period_fibre m q hq τ) e ?_ ?_ ?_
  · intro x
    change e₀ (weil_period_fibreMarking m q hq τ υ
      ((weil_period_fibre m q hq τ).W.J x)) = _
    rw [weil_period_fibreMarking_action, hJ]
    rfl
  · let e₀C := LinearEquiv.baseChange ℚ ℂ _ _ e₀
    have hcomp : e.toLinearMap.baseChange ℂ ∘ₗ
        (weil_period_homologyEquiv m q hq τ).toLinearMap =
        e₀.toLinearMap.baseChange ℂ ∘ₗ
          (weil_period_homologyEquiv m q hq υ).toLinearMap := by
      apply LinearMap.ext
      intro x
      change (LinearEquiv.baseChange ℚ ℂ _ _
        ((weil_period_fibreMarking m q hq τ υ).trans e₀))
          (weil_period_homologyEquiv m q hq τ x) = _
      rw [LinearEquiv.baseChange_trans]
      change e₀C ((LinearEquiv.baseChange ℚ ℂ _ _ (weil_period_fibreMarking m q hq τ υ))
        (weil_period_homologyEquiv m q hq τ x)) = e₀C (weil_period_homologyEquiv m q hq υ x)
      exact congrArg e₀C (weil_period_fibreMarking_comparison m q hq τ υ x)
    rw [← weil_period_marking_F m q hq τ, ← Submodule.map_comp, hcomp]
    exact hframe
  · change exteriorPower.map 2 (e₀.toLinearMap ∘ₗ (weil_period_fibreMarking m q hq τ υ).toLinearMap)
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X)
        (weil_period_fibre m q hq τ).pol) = _
    rw [exteriorPower.map_comp, LinearMap.comp_apply, weil_period_fibreMarking_polarization]
    exact hpol

theorem oriented_pow_sub_one_of_sq_zero_aux
    {G R : Type*} [Group G] [Ring R] (ρ : G →* R)
    (g : G) (N : R) (hρ : ρ g = 1 + N) (hN : N * N = 0)
    (c : ℕ) (reverse : Bool) :
    ρ ((if reverse then g⁻¹ else g) ^ c) - 1 =
      ((if reverse then -1 else 1 : ℤ) * (c : ℤ)) • N := by
  have power (A : R) (hA : A * A = 0) (n : ℕ) :
      (1 + A) ^ n = 1 + n • A := by
    induction n with
    | zero => simp only [pow_zero, zero_nsmul, add_zero]
    | succ n ih =>
      have hmul : (n • A) * A = 0 := by
        rw [nsmul_eq_mul, mul_assoc, hA, mul_zero]
      rw [pow_succ, ih]
      simp only [mul_add, add_mul, one_mul, mul_one, hmul, add_zero,
        succ_nsmul, add_assoc]
  have hinv : ρ g⁻¹ = 1 - N := by
    calc
      ρ g⁻¹ = ρ g⁻¹ * 1 := (mul_one _).symm
      _ = ρ g⁻¹ * ((1 + N) * (1 - N)) := by
        have hprod : (1 + N) * (1 - N) = 1 := by
          simp only [mul_sub, add_mul, one_mul, mul_one, hN, add_zero, add_sub_cancel_right]
        rw [hprod]
      _ = 1 - N := by
        rw [← hρ, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  cases reverse with
  | false =>
    simp only [Bool.false_eq_true, if_false, map_pow, hρ, power N hN, add_sub_cancel_left,
      one_mul, natCast_zsmul]
  | true =>
    have hneg : (-N) * (-N) = 0 := by rw [neg_mul_neg, hN]
    change ρ (g⁻¹ ^ c) - 1 = ((-1 : ℤ) * (c : ℤ)) • N
    rw [map_pow, hinv, sub_eq_add_neg (1 : R) N, power (-N) hneg, add_sub_cancel_left]
    rw [neg_one_mul, neg_zsmul, ← zsmul_neg, natCast_zsmul]

#print axioms weil_isogeny_at_marked_period_aux
#print axioms oriented_pow_sub_one_of_sq_zero_aux

end HodgeLean.Foundations.Program.G34Native
