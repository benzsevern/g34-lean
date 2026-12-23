module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSchemeLiftProofs

/-! # Symmetric levelled realization and graph coordinates of marked scheme lifts

A smooth proper lift carrying the generator and a lift of the line gives an
ordered-level symmetric Weil pair. The marked scheme determines the pair
up to isomorphism. Its first-order graph coordinates commute with changes of
coefficient module.
-/

open AlgebraicGeometry
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSchemeLift

open G34PaperModuliTangentGraph G34PaperModuliTangentSupport

variable {a b : ℤ} {sig d n : ℕ}

/-- Realize the marked scheme lift by a symmetric Weil pair with ordered level,
on an isomorphic scheme over the square-zero base and with the same reduction.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Prop. 2.2.2.3, Cor. 2.2.2.10 and Thm. 2.2.4.13 (checked in the small-lift specs). -/
public theorem exists_pointedWeilPair_of_schemeLift
    (hn : 3 ≤ n) (u : WeilPairWithoutTheta a b sig d n ℂ) : MarkedWeilSchemeLiftExistence u :=
  exists_pointedWeilPair_of_schemeLift_aux hn u

/-- A marked scheme isomorphism can be promoted to a Weil-pair isomorphism. The square-zero Picard
kernel over the complex numbers gives uniqueness of the symmetric line, and the ordered level
sections lift uniquely. Source: Stacks Project (2026), Lemma 37.4.1, Tag 0C6R; Lan (2021),
*Arithmetic compactifications of PEL-type Shimura varieties*, Cor. 2.2.2.10 and Cor. 2.2.4.8
(checked in the small-lift specs). -/
public theorem pointedWeilPair_iso_of_schemeLift_iso
    (hn : 3 ≤ n) (u : WeilPairWithoutTheta a b sig d n ℂ) : MarkedWeilSchemeLiftUniqueness u :=
  pointedWeilPair_iso_of_schemeLift_iso_aux hn u

/-- The two rank-`sig` character blocks of the first-order deformation are paired
graphs. The identification commutes with coefficient base change.
Source: G34 v1.5 §2.1 (checked against source); Lan (2021),
*Arithmetic compactifications of PEL-type Shimura varieties*,
Cor. 2.2.4.8, Cor. 2.2.4.10 and Eq. 2.2.4.11. -/
public theorem markedWeilSchemeLiftClasses_equiv_pairedGraphs
    (hdisc : b ^ 2 + 4 * a < 0) (u : WeilPairWithoutTheta a b sig d n ℂ) : MarkedWeilSchemeLiftGraphComparison u :=
  markedWeilSchemeLiftClasses_equiv_pairedGraphs_aux hdisc u


#print axioms exists_pointedWeilPair_of_schemeLift
#print axioms pointedWeilPair_iso_of_schemeLift_iso
#print axioms markedWeilSchemeLiftClasses_equiv_pairedGraphs

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSchemeLift
