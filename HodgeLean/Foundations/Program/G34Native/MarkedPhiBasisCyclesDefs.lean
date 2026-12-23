module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymCoordinatesDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbingDefs

@[expose] public section

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.WeilHermitian
open HodgeLean.Foundations.Program
open scoped Matrix BigOperators

namespace HodgeLean.Foundations.Program.G34Native

local notation "Index" => (Fin 4 ⊕ Fin 4)
local notation "P" => (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase)

/-- The Appendix A left and right classes on the marked reference Prym, read through
the selected cellular comparison.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2 and Appendix A, the paragraph "The basis";
`markedReferencePrymParabolicCoordinates`. -/
def markedPrymBasisCycle (i : Index) :
    WithJ (a := -3) (HQ (P).X 1) ⟨(P).W.J, (P).W.J_sq⟩ :=
  markedReferencePrymParabolicCoordinates.symm (Pi.basisFun ParabolicK Index i)

example (i : Index) :
    markedReferencePrymParabolicCoordinates (markedPrymBasisCycle i) =
      Pi.basisFun ParabolicK Index i :=
  markedReferencePrymParabolicCoordinates.apply_symm_apply _

open MarkedPlumbingAtlasDefs (plumbingLeft plumbingRight)

/-- Parameter increment of the first returning interval twist. The value on its
boundary word sums one translate for each turn in the printed tuple return period.
Source: G34 v1.5, Lemmas 7.2 and 8.2 and Appendix A, the interval and return-period table;
the cocycle identity applied to conjugation by a returning interval word. -/
def printedIntervalCycleParameterIncrement (j : Fin 17) (i : Index) :
    Fin 20 → Fin 6 → ParabolicK :=
  let l : Fin 20 := Fin.ofNat 20 (plumbingLeft j - 1)
  let r : Fin 20 := Fin.ofNat 20 (plumbingRight j - 1)
  let prod := (((List.finRange 20).filter (fun t ↦ l ≤ t ∧ t ≤ r)).map
    printedParabolicTuple).prod
  let value := pc_Q printedParabolicTuple l *ᵥ
    (∑ t ∈ Finset.univ.filter (fun t : Fin 20 ↦ l ≤ t ∧ t ≤ r),
      parabolicSignedValues (printedParabolicLambda i) t)
  let returnValue := if markedRootPlumbingHurwitzPeriod j = 1 then value
    else value + prod *ᵥ value
  fun t ↦ if l ≤ t ∧ t ≤ r then returnValue else 0

example (i : Index) : printedIntervalCycleParameterIncrement 5 i 0 = 0 := by
  unfold printedIntervalCycleParameterIncrement
  exact if_neg (by decide)

#print axioms markedPrymBasisCycle
#print axioms printedIntervalCycleParameterIncrement

end HodgeLean.Foundations.Program.G34Native
