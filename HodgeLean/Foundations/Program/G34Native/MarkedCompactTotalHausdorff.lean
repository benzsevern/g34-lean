module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalHausdorffProofs

import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalHausdorffProofs

/-! Implication from the global punctured covering to Hausdorff separation for its
germ-labelled filled total. -/

public section

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

/-- The quotient topology on the marked germ attachment is Hausdorff.
Source: `compact_total_overlap`, the local degree-two model `PowerDisc.filledProjection`,
and Mathlib's `t2Space_iff_of_isOpenQuotientMap`. -/
theorem compact_total_t2
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection) :
    @T2Space Total totalTopology :=
  compact_total_t2_aux hcover

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection) :
    @T2Space Total totalTopology :=
  compact_total_t2 hcover

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
