module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicGram
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicDimension

@[expose] public section

/-! # The retained basis and its Hermitian cup matrix -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The eight specified classes are independent in the actual parabolic quotient.
Source: G34 v1.5, Appendix A; their cup matrix has determinant 81. -/
theorem printedParabolicCocycle_independent :
    LinearIndependent ParabolicK printedParabolicCocycle := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hz : c = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero (by rw [g34b_S_det]; norm_num)
    funext i
    have h := congrArg (fun z => pc_SPar printedParabolicTuple 1
      (printedParabolicCocycle i) z) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero,
      printedParabolicCocycle_gram] at h
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_comm] using h
  exact congrFun hz

/-- The basis consists of the original eight Appendix A classes, in their original order.
Source: G34 v1.5, Appendix A; dimension eight and the nonzero cup determinant. -/
def printedParabolicBasis : Module.Basis (Fin 4 ⊕ Fin 4) ParabolicK
    (pc_Vpar printedParabolicTuple) :=
  basisOfLinearIndependentOfCardEqFinrank printedParabolicCocycle_independent
    (by rw [Fintype.card_sum, Fintype.card_fin,
      printedParabolicTuple_finrank])

/-- No arbitrary choice of coordinates replaces a printed class.
Source: the basis construction from the specified independent family. -/
theorem printedParabolicBasis_apply (i : Fin 4 ⊕ Fin 4) :
    printedParabolicBasis i = printedParabolicCocycle i := by
  simp [printedParabolicBasis]

/-- The geometric parabolic Hermitian form h = √-3 times the descended cup product.
Source: G34 v1.5, Section 7, h = ϑ𝒮. -/
def printedParabolicHermitian :
    pc_Vpar printedParabolicTuple →ₗ⋆[ParabolicK]
      pc_Vpar printedParabolicTuple →ₗ[ParabolicK] ParabolicK :=
  (QuadraticAlgebra.omega : ParabolicK) • pc_SPar printedParabolicTuple 1

/-- The retained basis gives exactly the printed Hermitian matrix, with scale one.
Source: G34 v1.5, Lemma 7.2 and Appendix A. -/
theorem printedParabolicBasis_gram :
    LinearMap.toMatrix₂ printedParabolicBasis printedParabolicBasis
      printedParabolicHermitian = g34b_hGram := by
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix₂_apply, printedParabolicBasis_apply, printedParabolicBasis_apply]
  exact printedParabolicCocycle_hermitian_gram i j

#print axioms printedParabolicCocycle_independent
#print axioms printedParabolicBasis
#print axioms printedParabolicBasis_apply
#print axioms printedParabolicHermitian
#print axioms printedParabolicBasis_gram
end HodgeLean.Foundations.Program.G34Native
