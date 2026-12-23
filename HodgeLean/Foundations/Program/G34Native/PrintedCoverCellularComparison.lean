module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicUnitary
public import HodgeLean.Foundations.Program.G34Native.ParabolicCellularSimilarity

@[expose] public section

/-! # Cellular comparison at each retained cover's own tuple -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The Hermitian cup expression for each cover's own coefficient-field tuple.
Source: G34 v1.5, Section 7, h = ϑ𝒮; Lemma 7.2. -/
def printedCoverParabolicHermitian (s : PrintedCoverIndex) :
    pc_Vpar (printedCoverParabolicTuple s) →ₗ⋆[ParabolicK]
      pc_Vpar (printedCoverParabolicTuple s) →ₗ[ParabolicK] ParabolicK :=
  (QuadraticAlgebra.omega : ParabolicK) • pc_SPar (printedCoverParabolicTuple s) 1

/-- The algebraic cellular comparison uses the root tuple of the same selected cover.
Source: Brown, Cohomology of Groups, Ch. III, §5; G34 v1.5, Section 7. -/
def printedCoverCellularEquiv (s : PrintedCoverIndex) :
    pc_Vpar (printedCoverParabolicTuple s) ≃ₗ[ParabolicK]
      hg_eqH1 printedParabolicRepresentation (printedCover s).root :=
  parabolicCellularEquiv _ _ (printedCover_root_product s)

/-- The cellular cup product has the actual group order as scale, at every retained index.
This is an algebraic comparison; it makes no assertion about geometric attachments.
Source: G34 v1.5, Proposition 7.1, Step 3; `parabolicCellularEquiv_cup`. -/
theorem printedCoverCellular_cup (s : PrintedCoverIndex)
    (x y : hg_eqH1 printedParabolicRepresentation (printedCover s).root) :
    (QuadraticAlgebra.omega : ParabolicK) *
        hg4_cupH1 printedParabolicRepresentation (printedCover s).root 1 x y =
      (Fintype.card PrintedReflectionGroup : ParabolicK) *
        printedCoverParabolicHermitian s
          ((printedCoverCellularEquiv s).symm x) ((printedCoverCellularEquiv s).symm y) := by
  rw [parabolicCellularEquiv_cup _ _ (printedCover_root_product s) 1
    (by simp only [Matrix.conjTranspose_one]) printedParabolicRepresentation_unitary]
  change (QuadraticAlgebra.omega : ParabolicK) * (_ * _) = _ *
    ((QuadraticAlgebra.omega : ParabolicK) * _)
  dsimp only [printedCoverCellularEquiv, printedCoverParabolicTuple]
  ring_nf
  rfl

/-- The group-order contribution cannot turn a nonzero rational comparison scale into zero.
Source: characteristic zero and finiteness of the retained reflection group. -/
theorem printedCoverCellular_scale_ne_zero (c : ℚ) (hc : c ≠ 0) :
    c * (Fintype.card PrintedReflectionGroup : ℚ) ≠ 0 :=
  mul_ne_zero hc (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

#print axioms printedCoverParabolicHermitian
#print axioms printedCoverCellularEquiv
#print axioms printedCoverCellular_cup
#print axioms printedCoverCellular_scale_ne_zero
end HodgeLean.Foundations.Program.G34Native
