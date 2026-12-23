module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriodProofs

/-! # G34 Q0 unit 7 local marked period chart

The implication uses smoothness of the paper base and a normalized fibre marking at a point
of the local neighborhood. It gives one continued marking and the holomorphic period readout
for the same paper family. Reconstruction of the exact Weil pair is package 2.
-/

public section

open AlgebraicGeometry TopologicalSpace

namespace HodgeLean.Foundations.Program.G34Native.G34PaperLocalMarkedPeriod

open G34PaperHmwc

/-- Near each point of the smooth paper component, an ordered marking at any point of the
neighborhood extends flatly, with holomorphic period in the paper domain. Source: G34 v1.5,
`subsec:moduli`, `lem:constancy` and proof of `thm:transfer`, TeX 149–150, 209–214 and 369–371
(checked against source). Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§2.6 and
8.2 (citation not checked against the text). -/
theorem paperFamily_hasLocalMarkedPeriodChart {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [Smooth (K.paper D).hom]
    (x : ComplexPoint (K.paper D))
    (hsym : ∃ W : Opens (ComplexPoint (K.paper D)), x ∈ W ∧
      ∀ (b : W) (P : PaperFibrePresentation K D b.val), P.IsSymmetric hn) :
    paperFamily_hasLocalMarkedPeriodChart_target K D hn x :=
  paperFamily_hasLocalMarkedPeriodChart_aux K D hn x hsym

#print axioms paperFamily_hasLocalMarkedPeriodChart

end HodgeLean.Foundations.Program.G34Native.G34PaperLocalMarkedPeriod
