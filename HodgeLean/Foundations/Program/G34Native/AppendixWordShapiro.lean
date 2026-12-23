module

public import HodgeLean.Foundations.Program.G34Native.AppendixWordShapiroProofs

/-!
# Shapiro evaluation of closed Appendix words

Implication from the Appendix cells, the monodromy fixing the marked sheet,
and a crossed cocycle with the printed action and local values.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Matrix
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells

namespace HodgeLean.Foundations.Program.G34Native.AppendixWordShapiro

open AppendixClosedLiftWord (Word wordClass edgeChain regularEdge nextSheet)

local notation "C₀" => markedPrintedCover printedCoverBase
local notation "Π₀" => FundamentalGroup (GaloisCurveCover.puncturedBase C₀) appendixBasepoint
local notation "V" => Fin 6 → ParabolicK
local notation "T" => printedCoverParabolicTuple printedCoverBase

set_option maxHeartbeats 400000 in
/-- The oriented edge chain of a closed signed word evaluates to the negated
root coordinate of its crossed cocycle.
Source: G34 v1.5, §7, Proposition 7.1 Step 3 and Lemma 7.2 with Figure 1
(checked against source); `hg4_shapiroZ` and `hg_shapiro_rotate`. -/
theorem appendix_closed_word_shapiro
    (A : AppendixCells) (w : Word)
    (hfix : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
      A.sheet (wordClass w) = 1)
    (p : pc_Z T) (ρ : Π₀ →* Multiplicative (AddAut V)) (u : Π₀ → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ i v, (ρ (appendixBaseClasses i)).toAdd v = (T i).mulVec v)
    (hp : ∀ i, u (appendixBaseClasses i) = pc_c T p.val i)
    (z : LinearMap.ker (hg2_bd1 ℤ (C₀).root)) (hz : z.1 = edgeChain 1 w) :
    printedRootCharacter (C₀).root
        (printedTupleCellularEquiv printedCoverBase (C₀).root
          (markedPrintedCover_root_eq printedCoverBase) (Submodule.Quotient.mk p))
        (Submodule.Quotient.mk z) =
      -printedRootFunctional (u (wordClass w)) :=
  Proofs.appendix_closed_word_shapiro_aux A w hfix p ρ u hu hρ hp z hz

set_option maxHeartbeats 400000 in
example
    (A : AppendixCells) (w : Word)
    (hfix : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
      A.sheet (wordClass w) = 1)
    (p : pc_Z T) (ρ : Π₀ →* Multiplicative (AddAut V)) (u : Π₀ → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ i v, (ρ (appendixBaseClasses i)).toAdd v = (T i).mulVec v)
    (hp : ∀ i, u (appendixBaseClasses i) = pc_c T p.val i)
    (z : LinearMap.ker (hg2_bd1 ℤ (C₀).root)) (hz : z.1 = edgeChain 1 w) :
    printedRootCharacter (C₀).root
        (printedTupleCellularEquiv printedCoverBase (C₀).root
          (markedPrintedCover_root_eq printedCoverBase) (Submodule.Quotient.mk p))
        (Submodule.Quotient.mk z) =
      -printedRootFunctional (u (wordClass w)) :=
  appendix_closed_word_shapiro A w hfix p ρ u hu hρ hp z hz

#print axioms appendix_closed_word_shapiro

end HodgeLean.Foundations.Program.G34Native.AppendixWordShapiro
