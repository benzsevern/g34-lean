module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocusProofs

/-! # U4c-2 geometric inputs

The Hodge plane of the actual analytified pullback varies holomorphically in
its transported marking. Pointwise integral Hodge isomorphisms give scheme
isomorphisms with the specified pullback. The U4c-2 assembly consumes these
through `G34PaperModuliU4cReMarkingSteps`.
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocus

/-- The coincidence of transported Hodge planes with the fixed G34 planes is closed analytic.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II*, Amer. J. Math. 90 (1968), §1(a),
Thm. 1.1 and §1(b), Thm. 1.27(i) (checked against source). -/
theorem transportedHodgePlaneCoincidence_isClosedAnalytic :
    transportedHodgePlaneCoincidence_isClosedAnalytic_target :=
  transportedHodgePlaneCoincidence_isClosedAnalytic_aux

/-- Integral Hodge isomorphisms in the normalized transport are realized by fibre isomorphisms.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Prop. 1.2.1 and
App. A, Cor. A.4 (checked against source). -/
theorem transportedLatticeHodgeIso_iff : transportedLatticeHodgeIso_iff_target :=
  transportedLatticeHodgeIso_iff_aux

#print axioms transportedHodgePlaneCoincidence_isClosedAnalytic
#print axioms transportedLatticeHodgeIso_iff

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocus
