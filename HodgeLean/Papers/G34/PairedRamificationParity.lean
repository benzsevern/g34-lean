module
-- shake: keep-all

public import HodgeLean.Papers.G34.PairedRamificationParityProofs

noncomputable section

open HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
open scoped BigOperators

namespace HodgeLean.Papers.G34

/-! Rank parity on the retained supplier rows over the printed Hurwitz component.
This is the implication from the marked family and its retained support to the
parity premise for ordered occurrence degrees.
-/

/-- Every retained supplier row has even rank on each marking of the printed component.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5, §4 Lemma 4.2 and §5 Theorem 5.1 (proof), checked against source. -/
public theorem marked_retained_rank_mod_two
    (s : PrintedCoverIndex) (b : support) :
    rank s b % 2 = 0 :=
  marked_retained_rank_mod_two_aux s b

example : (4 - 2 * 1 + 2 * 0 : ℕ) % 2 = 0 := by decide

#print axioms marked_retained_rank_mod_two

end HodgeLean.Papers.G34
