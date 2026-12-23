module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowOrientedWalkProofs

/-! An implication from the printed compact cover family and its selected chart walks
to oriented representatives of integral continuation. The crossing construction is
deferred to the matched-crossings supplier. -/

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowOrientedWalk

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover)
open MarkedFullBaseMatchedCrossings (IsOrientedC1)

set_option maxHeartbeats 400000 in
/-- An oriented representative of the selected compact move on integral homology.
Source: G34 v1.5, §3.2, proof of Lemma 3.5 (flatness application).
The representative uses `orientedC1_representative_of_tentLift` on the two
lifts from each common-window centre and compares walks on integral homology. -/
theorem compactMove_exists_orientedRepresentative
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c) :
    ∃ e : (centreCover b).C ≃ₜ (centreCover c).C,
      b6m_H1Equiv e = b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) ∧
        IsOrientedC1 e :=
  compactMove_exists_orientedRepresentative_aux hcover hmono walks path

#print axioms compactMove_exists_orientedRepresentative

end HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowOrientedWalk
