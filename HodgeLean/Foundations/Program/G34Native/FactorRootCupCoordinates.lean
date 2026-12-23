module

public import HodgeLean.Foundations.Program.G34Native.PrintedRootCup
public import HodgeLean.Foundations.Program.G34Native.CellularCupRepresentatives

@[expose] public section

/-! # Rational coordinates of the fixed root cup pairing -/
set_option maxHeartbeats 200000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The real part of the root cup form is the sum of the two rational scalar
cup pairings, with coefficient three on the imaginary coordinates.
Source: G34 v1.5, Proposition 7.1, Step 3 and Appendix A; ω² = -3. -/
theorem printedRootCup_real_coordinates {r : ℕ} (g : Fin r → PrintedReflectionGroup)
    (α β : hg_Edge PrintedReflectionGroup r → Fin 6 → ParabolicK)
    (hα : α ∈ hg_eqCochain1 printedParabolicRepresentation)
    (hβ : β ∈ hg_eqCochain1 printedParabolicRepresentation) :
    (hg4_cupForm g 1 α β).re =
      hga_cupEval ℚ g (fun e => (printedRootFunctional (α e)).re)
        (fun e => (printedRootFunctional (β e)).re) +
      3 * hga_cupEval ℚ g (fun e => (printedRootFunctional (α e)).im)
        (fun e => (printedRootFunctional (β e)).im) := by
  rw [← printedRootFunctional_cup g α β hα hβ]
  unfold hga_cupEval
  rw [hga_orient_evaluation_eq_fundEval, hga_orient_evaluation_eq_fundEval]
  change (QuadraticAlgebra.reₗ (-3 : ℚ) 0 : ParabolicK →ₗ[ℚ] ℚ)
    (hg_fundEval (fun τ => star (printedRootFunctional (α (hg_face2 τ))) *
      printedRootFunctional (β (hg_face0 g τ)))) = _
  simp only [hg_fundEval, map_sum, map_sub, QuadraticAlgebra.reₗ,
    LinearMap.coe_mk, AddHom.coe_mk, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [hg_face2, hg_face0, hg2_face2, hg2_face0]
  ring

end HodgeLean.Foundations.Program.G34Native
