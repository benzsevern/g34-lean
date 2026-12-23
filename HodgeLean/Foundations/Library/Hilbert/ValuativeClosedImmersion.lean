module
-- shake: keep-all

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! # Closed immersions from the existence half of the valuative criterion (H-hilb unit U5)

PAPER: weil-qsqrt3-v1.5.tex l.357 ("the standard argument with relative Hilbert schemes", citing
Voisin II §3.3.2 pp.90-94). The paper is silent on closedness of the Hilbert locus; standard source
Nitsure, FGA Explained ch.5 §5.6 (closedness by the valuative criterion), citation not checked
against the text.

Generic step of U5: a quasi-compact immersion with the existence half of Mathlib's valuative
criterion (`ValuativeCriterion.Existence`, valuation rings) is a closed immersion. Through
`UniversallyClosed.of_valuativeCriterion` the immersion is universally closed, so its range is
closed, and `IsClosedImmersion.of_isPreimmersion` applies. The contrapositive is the falsifier
used by the U5 checks.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Hilbert

/-- A quasi-compact immersion that satisfies the existence half of the valuative criterion is a
closed immersion: it is universally closed, so its range is closed.
Source: Stacks Project (2026 online version), Tag 01KF (valuative criterion for universal
closedness, Lemma 29.42.1), through Mathlib's `UniversallyClosed.of_valuativeCriterion`; checked
against the Mathlib source. -/
theorem isClosedImmersion_of_valuativeExistence {X Y : Scheme.{0}} (f : X ⟶ Y) [IsImmersion f]
    [QuasiCompact f] (hf : ValuativeCriterion.Existence f) : IsClosedImmersion f := by
  have := UniversallyClosed.of_valuativeCriterion f hf
  exact IsClosedImmersion.of_isPreimmersion f f.isClosedMap.isClosed_range

/-- Contrapositive: a quasi-compact immersion whose range is not closed fails the existence half of
the valuative criterion (some valuative square has no lift).
Source: Stacks Project (2026 online version), Tag 01KF (valuative criterion), contrapositive form. -/
theorem not_valuativeExistence_of_not_isClosed_range {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsImmersion f] [QuasiCompact f] (hf : ¬ IsClosed (Set.range f)) :
    ¬ ValuativeCriterion.Existence f := fun h =>
  hf (isClosedImmersion_of_valuativeExistence f h).isClosedEmbedding.isClosed_range

example {X Y : Scheme.{0}} (f : X ⟶ Y) [IsImmersion f] [QuasiCompact f]
    (hf : ValuativeCriterion.Existence f) : IsClosedImmersion f :=
  isClosedImmersion_of_valuativeExistence f hf

#print axioms isClosedImmersion_of_valuativeExistence
#print axioms not_valuativeExistence_of_not_isClosed_range

end HodgeLean.Foundations.Library.Hilbert
