module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactPrintedDeckProofs

/-! Implication from the static reference monodromy to the labelled compact
deck maps and their action on the reference orbit. -/

public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter includeCentre)

local notation "StaticLoop" => FundamentalGroup
  (GaloisCurveCover.puncturedBase (centreCover referenceParameter))
  (centreInfinity referenceParameter)

/-- The compact map depends on the printed label of its static representative.
Source: `sheetSubgroup`, `IsQuotientCoveringMap.ker_fundamentalGroupToMulOpposite`,
and the seam and vertical-germ labels in `MarkedCompactTotal.pointLabel`. -/
theorem compactDeck_of_printedStaticLabel (l : StaticLoop) (x : Total) :
    compactDeck (FundamentalGroup.map (includeCentre referenceParameter)
      (centreInfinity referenceParameter) l) x = printedCompactDeck (printedStaticLabel l) x :=
  compactDeck_of_printedStaticLabel_aux l x

example (l : StaticLoop) (x : Total) :
    compactDeck (FundamentalGroup.map (includeCentre referenceParameter)
      (centreInfinity referenceParameter) l) x = printedCompactDeck (printedStaticLabel l) x :=
  compactDeck_of_printedStaticLabel l x

/-- On the reference orbit the compact map acts by left multiplication in the printed group.
Source: reference loop lifting and `PathSubgroupCover.prefixSheet`. -/
theorem printedCompactDeck_referenceSheet (g h : PrintedReflectionGroup) :
    printedCompactDeck g (printedReferenceSheet h) = printedReferenceSheet (g * h) :=
  printedCompactDeck_referenceSheet_aux g h

example (g h : PrintedReflectionGroup) :
    printedCompactDeck g (printedReferenceSheet h) = printedReferenceSheet (g * h) :=
  printedCompactDeck_referenceSheet g h

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
