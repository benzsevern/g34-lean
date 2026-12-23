module

public import HodgeLean.Foundations.Program.G34Native.PrintedIrreducible

@[expose] public section

/-! # The retained root functional separates orbits -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Pairing with the conjugated first printed root, retaining its original normalization.
Source: G34 v1.5, Appendix A, the Hermitian reflection formula. -/
def printedComplexRootFunctional : (Fin 6 → ℂ) →ₗ[ℂ] ℂ where
  toFun x := g34h_root (-1 - skelg34_omega) 0 ⬝ᵥ x
  map_add' x y := dotProduct_add _ x y
  map_smul' a x := by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]

/-- The first root functional detects every vector through its original group orbit.
The argument uses the actual ten reflections and the nonzero printed root pairings.
Source: G34 v1.5, Appendix A; `printedRoot_pairings_separate`. -/
theorem printedComplexRootFunctional_orbit_separates (x : Fin 6 → ℂ)
    (hx : ∀ h : PrintedReflectionGroup,
      printedComplexRootFunctional (printedRepresentation h x) = 0) : x = 0 := by
  have hx₀ : printedComplexRootFunctional x = 0 := by
    simpa only [map_one, Module.End.one_apply] using hx 1
  apply printedRoot_pairings_separate
  intro i
  have hd := congrArg printedComplexRootFunctional (printedRepresentation_difference i x)
  rw [map_sub, hx₀, hx, sub_self, map_smul] at hd
  have hpair : printedComplexRootFunctional (g34h_root skelg34_omega i) ≠ 0 :=
    (printedRootPair_nonzero i).1
  have hz : ((2 / g34h_rootNorm skelg34_omega i) *
      (∑ k, g34h_root (-1 - skelg34_omega) i k * x k)) = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_right hpair
  exact (mul_eq_zero.mp hz).resolve_left
    (div_ne_zero (by norm_num) (printedRootNorm_nonzero i))

#print axioms printedComplexRootFunctional
#print axioms printedComplexRootFunctional_orbit_separates
end HodgeLean.Foundations.Program.G34Native
