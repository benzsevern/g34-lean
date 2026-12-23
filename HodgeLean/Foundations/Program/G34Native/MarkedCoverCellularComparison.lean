module

public import HodgeLean.Foundations.Program.G34Native.MarkedCoverFamily
public import HodgeLean.Foundations.Program.G34Native.PrintedComponentParabolicComparison

@[expose] public section

/-! # Cellular coordinates for the marked selection -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The two selections retain the same root tuple.
Source: `markedPrintedCover_marking` and `printedCover_marking`. -/
theorem markedPrintedCover_root_eq (s : PrintedCoverIndex) :
    (markedPrintedCover s).root = (printedCover s).root :=
  (markedPrintedCover_marking s).1.trans (printedCover_marking s).1.symm

/-- Transport cellular coordinates along equality of the root tuples.
Source: substitution in `printedCoverCellularEquiv`. -/
def printedTupleCellularEquiv (s : PrintedCoverIndex)
    (g : Fin 20 → PrintedReflectionGroup) (h : g = (printedCover s).root) :
    pc_Vpar (printedCoverParabolicTuple s) ≃ₗ[ParabolicK]
      hg_eqH1 printedParabolicRepresentation g :=
  h ▸ printedCoverCellularEquiv s

/-- Tuple transport retains the group-order normalization.
Source: `printedCoverCellular_cup`. -/
theorem printedTupleCellular_cup (s : PrintedCoverIndex)
    (g : Fin 20 → PrintedReflectionGroup) (h : g = (printedCover s).root)
    (x y : hg_eqH1 printedParabolicRepresentation g) :
    (QuadraticAlgebra.omega : ParabolicK) *
        hg4_cupH1 printedParabolicRepresentation g 1 x y =
      (Fintype.card PrintedReflectionGroup : ParabolicK) *
        printedCoverParabolicHermitian s
          ((printedTupleCellularEquiv s g h).symm x)
          ((printedTupleCellularEquiv s g h).symm y) := by
  subst g
  exact printedCoverCellular_cup s x y

#print axioms markedPrintedCover_root_eq
#print axioms printedTupleCellularEquiv
#print axioms printedTupleCellular_cup
end HodgeLean.Foundations.Program.G34Native
