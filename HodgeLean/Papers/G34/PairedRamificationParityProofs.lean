module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors

import HodgeLean.Foundations.Library.Curves.PairedRamificationParity
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverCellularComparison
import HodgeLean.Papers.G34.MarkedLocalCountProofs

noncomputable section

open HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
open HodgeLean.Foundations
open scoped BigOperators

namespace HodgeLean.Papers.G34

namespace PairedRamificationParityChecks

set_option maxHeartbeats 400000 in
/-- The doubled roots on the actual marked base cover.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5, §9, TeX lines 527–534, checked against source. -/
public theorem printedBase_roots_paired (i : Fin 10) :
    let root := (markedPrintedGeometricPrymFamily.cover printedCoverBase).root
    root (finProdFinEquiv (i, (0 : Fin 2))) = root (finProdFinEquiv (i, (1 : Fin 2))) := by
  dsimp only
  rw [markedPrintedGeometricPrymFamily_cover, markedPrintedCover_root_eq,
    (printedCover_marking printedCoverBase).1]
  change printedMonodromy (finProdFinEquiv (i, (0 : Fin 2))) =
    printedMonodromy (finProdFinEquiv (i, (1 : Fin 2)))
  unfold printedMonodromy
  apply congrArg printedGenerator
  apply Fin.ext
  change (0 + 2 * i.val) / 2 = (1 + 2 * i.val) / 2
  omega

end PairedRamificationParityChecks

set_option maxHeartbeats 400000 in
public theorem marked_retained_rank_mod_two_aux
    (s : PrintedCoverIndex) (b : support) :
    rank s b % 2 = 0 := by
  rw [rank_eq_reference s b]
  apply Nat.even_iff.mp
  exact PairedRamificationParity.rank_even_of_pairedLocalCount (n := 10)
    (markedPrintedGeometricPrymFamily.cover printedCoverBase).root
    PairedRamificationParityChecks.printedBase_roots_paired
    (expansion.subgroup b) (expansion.character b) (rank printedCoverBase b)
    (Nat.card (PrintedReflectionGroup ⧸ expansion.subgroup b)) 0
    (by simpa only [PairedRamificationParity.coinducedLine, Nat.cast_zero, mul_zero, add_zero] using
      MarkedLocalCountProofs.rank_eq_sum_coind_ranks printedCoverBase b)

#print axioms marked_retained_rank_mod_two_aux

end HodgeLean.Papers.G34
