module

public import HodgeLean.Foundations.Program.G34Native.PrintedCubicSupport
public import HodgeLean.Blocks.Weil.Basic

@[expose] public section

/-! # The two scalar quadratic actions on the printed complex constituents -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The fixed quadratic coefficients evaluate to the retained difference of cubic actions.
Source: G34 Lemma 3.3; the integral group ring. -/
theorem printedQuadraticCoefficient_representation {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ PrintedReflectionGroup V) :
    (∑ g, (printedQuadraticCoefficient g : ℂ) • ρ g) =
      ρ printedQuadraticScalar - ρ printedQuadraticScalar⁻¹ := by
  classical
  simp only [printedQuadraticCoefficient, Int.cast_sub, Int.cast_ite, Int.cast_one,
    Int.cast_zero, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The original printed constituent has the positive quadratic scalar.
Source: G34 Lemma 3.3 and Appendix A. -/
theorem printedQuadratic_scalar :
    (∑ g, (printedQuadraticCoefficient g : ℂ) • printedRepresentation g) =
      HodgeBlocks.WeilAction.omegaC 3 • LinearMap.id := by
  rw [printedQuadraticCoefficient_representation, printedRepresentation_scalar,
    printedRepresentation_inverse_scalar, ← sub_smul]
  congr 1
  have hω : skelg34_omega ^ 2 = -1 - skelg34_omega := by
    linear_combination g34h_omega_sq_add
  rw [hω]
  norm_num only [HodgeBlocks.WeilAction.omegaC, Rat.cast_ofNat]
  dsimp [skelg34_omega]
  ring

/-- The quadratic scalar is purely imaginary.
Source: the definition of the chosen complex embedding of ℚ(√-3). -/
theorem printedQuadratic_scalar_conjugate :
    star (HodgeBlocks.WeilAction.omegaC 3) = -HodgeBlocks.WeilAction.omegaC 3 := by
  simp [HodgeBlocks.WeilAction.omegaC, star_mul, mul_comm]

/-- The two quadratic embeddings are distinct.
Source: positivity of √3; G34 Lemma 3.3. -/
theorem printedQuadratic_scalars_distinct :
    HodgeBlocks.WeilAction.omegaC 3 ≠ -HodgeBlocks.WeilAction.omegaC 3 := by
  have hn : HodgeBlocks.WeilAction.omegaC 3 ≠ 0 := by
    unfold HodgeBlocks.WeilAction.omegaC
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (ne_of_gt (Real.sqrt_pos.2 (by norm_num))))
  intro h
  apply hn
  linear_combination (1 / 2 : ℂ) * h

/-- Integral coefficients evaluate compatibly with the retained conjugate representation.
Source: Serre, Linear Representations of Finite Groups, §6. -/
theorem printedQuadratic_bar_val (v : HurwitzPrymRex_Bar (Fin 6 → ℂ)) :
    ((∑ g, (printedQuadraticCoefficient g : ℂ) •
      HurwitzPrymRex_barRep printedRepresentation g) v).val =
      (∑ g, (printedQuadraticCoefficient g : ℂ) • printedRepresentation g) v.val := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  change HurwitzPrymRex_Bar.addEquiv (∑ g,
    (printedQuadraticCoefficient g : ℂ) • HurwitzPrymRex_barRep printedRepresentation g v) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g _
  change star (printedQuadraticCoefficient g : ℂ) • printedRepresentation g v.val = _
  simp only [star_intCast]

/-- The conjugate constituent has the negative quadratic scalar.
Source: G34 Lemma 3.3; Serre, §6. -/
theorem printedQuadratic_bar_scalar :
    (∑ g, (printedQuadraticCoefficient g : ℂ) •
      HurwitzPrymRex_barRep printedRepresentation g) =
      (-HodgeBlocks.WeilAction.omegaC 3) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply HurwitzPrymRex_Bar.ext
  rw [printedQuadratic_bar_val, printedQuadratic_scalar]
  change HodgeBlocks.WeilAction.omegaC 3 • v.val =
    star (-HodgeBlocks.WeilAction.omegaC 3) • v.val
  rw [star_neg, printedQuadratic_scalar_conjugate, neg_neg]

/-- The same quadratic element commutes with every target group action.
Source: G34 Lemma 3.3; centrality of the retained cubic scalar word. -/
theorem printedQuadratic_commutes_representation {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ PrintedReflectionGroup V) (g : PrintedReflectionGroup) :
    (∑ k, (printedQuadraticCoefficient k : ℂ) • ρ k) * ρ g =
      ρ g * (∑ k, (printedQuadraticCoefficient k : ℂ) • ρ k) := by
  have h₁ : ρ printedQuadraticScalar * ρ g = ρ g * ρ printedQuadraticScalar := by
    rw [← map_mul, ← map_mul, printedQuadraticScalar_central]
  have hi : printedQuadraticScalar⁻¹ * g = g * printedQuadraticScalar⁻¹ :=
    (show Commute printedQuadraticScalar g from printedQuadraticScalar_central g).inv_left
  have h₂ : ρ printedQuadraticScalar⁻¹ * ρ g = ρ g * ρ printedQuadraticScalar⁻¹ := by
    rw [← map_mul, ← map_mul, hi]
  rw [printedQuadraticCoefficient_representation, sub_mul, mul_sub, h₁, h₂]

#print axioms printedQuadraticCoefficient_representation
#print axioms printedQuadratic_scalar
#print axioms printedQuadratic_scalar_conjugate
#print axioms printedQuadratic_scalars_distinct
#print axioms printedQuadratic_bar_val
#print axioms printedQuadratic_bar_scalar
#print axioms printedQuadratic_commutes_representation
end HodgeLean.Foundations.Program.G34Native
