module

public import HodgeLean.Foundations.Program.G34Native.PrintedRootCharacter
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicPrimitiveMatrix
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicQuadraticMatrix
public import HodgeLean.Foundations.Program.G34Native.CellularCharacterOperators

@[expose] public section

/-! # The retained primitive equation for the actual root characters -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The first root functional extracts the reflection difference with coefficient two.
Source: G34 v1.5, Appendix A, the normalized reflection formula. -/
theorem printedRootFunctional_reflection_difference (x : Fin 6 → ParabolicK) :
    printedRootFunctional (x - printedParabolicRepresentation (printedGenerator 0) *ᵥ x) =
      2 * printedRootFunctional x := by
  have hn : g34h_rootNorm g34b_ω 0 ≠ 0 := by
    rw [g34h_rootNorm_eq_aux _ parabolic_omega_relation]
    norm_num
  have hd : x - printedParabolicRepresentation (printedGenerator 0) *ᵥ x =
      ((2 / g34h_rootNorm g34b_ω 0) * printedRootFunctional x) • g34h_root g34b_ω 0 := by
    rw [printedParabolicRepresentation_generator, g34h_refl, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    funext k
    simp only [printedRootFunctional, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, sub_sub_cancel, op_smul_eq_smul, smul_eq_mul]
    ring
  rw [hd, map_smul]
  have hr : printedRootFunctional (g34h_root g34b_ω 0) = g34h_rootNorm g34b_ω 0 := rfl
  rw [hr]
  change ((2 / g34h_rootNorm g34b_ω 0) * printedRootFunctional x) *
    g34h_rootNorm g34b_ω 0 = _
  field_simp

/-- Evaluation transports the literal integral group-ring action to the supplied
representation matrix, before taking a root coordinate.
Source: Brown, Cohomology of Groups, Ch. III, §5; Serre, §6. -/
theorem equivariantCellularCharacters_groupRing {G K ι : Type}
    [Group G] [Fintype G] [Field K] [Fintype ι] [DecidableEq ι]
    {r : ℕ} (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a : G → ℤ) (c : hg_eqH1 σ g) (z : hg2_H1 ℤ g) :
    equivariantCellularCharacters σ g c (cellularGroupRing g a z) =
      (∑ h, (a h : K) • σ h) *ᵥ equivariantCellularCharacters σ g c z := by
  simp only [cellularGroupRing, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_zsmul, equivariantCellularCharacters_act,
    Matrix.sum_mulVec, Matrix.smul_mulVec, Int.cast_smul_eq_zsmul]

/-- The root character has the exact original primitive numerator eigenvalue.
Source: G34 v1.5, Proposition 7.1; Serre, §6, primitive character selection. -/
theorem printedRootCharacter_projector {r : ℕ} (g : Fin r → PrintedReflectionGroup)
    (c : hg_eqH1 printedParabolicRepresentation g) (z : hg2_H1 ℤ g) :
    printedRootCharacter g c (cellularGroupRing g printedPrimitiveCoefficient z) =
      (printedPrimitiveDenominator : ParabolicK) * printedRootCharacter g c z := by
  change printedRootFunctional
    (equivariantCellularCharacters printedParabolicRepresentation g c
      (cellularGroupRing g printedPrimitiveCoefficient z)) = _
  rw [equivariantCellularCharacters_groupRing, printedParabolicPrimitive_matrix,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, map_smul,
    printedRootFunctional_reflection_difference]
  change ((printedCharacterDenominator : ParabolicK) *
    (Fintype.card PrintedReflectionGroup : ParabolicK)) *
      (2 * printedRootFunctional (equivariantCellularCharacters printedParabolicRepresentation g c z)) = _
  change _ = (printedPrimitiveDenominator : ParabolicK) *
    printedRootFunctional (equivariantCellularCharacters printedParabolicRepresentation g c z)
  simp only [printedPrimitiveDenominator, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The same root character has the positive quadratic eigenvalue, with no conjugation.
Source: G34 v1.5, Lemma 3.3; the retained scalar-word certificate. -/
theorem printedRootCharacter_quadratic {r : ℕ} (g : Fin r → PrintedReflectionGroup)
    (c : hg_eqH1 printedParabolicRepresentation g) (z : hg2_H1 ℤ g) :
    printedRootCharacter g c (cellularGroupRing g printedQuadraticCoefficient z) =
      (QuadraticAlgebra.omega : ParabolicK) * printedRootCharacter g c z := by
  change printedRootFunctional
    (equivariantCellularCharacters printedParabolicRepresentation g c
      (cellularGroupRing g printedQuadraticCoefficient z)) = _
  rw [equivariantCellularCharacters_groupRing, printedParabolicQuadratic_matrix,
    Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]
  rfl

#print axioms printedRootFunctional_reflection_difference
#print axioms equivariantCellularCharacters_groupRing
#print axioms printedRootCharacter_projector
#print axioms printedRootCharacter_quadratic
end HodgeLean.Foundations.Program.G34Native
