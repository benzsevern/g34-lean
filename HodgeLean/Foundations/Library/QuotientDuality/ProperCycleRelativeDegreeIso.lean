module

public import HodgeLean.Foundations.Library.QuotientDuality.ProperCycleRelativeDegreeTransport

@[expose] public section

/-! # Original module equality isomorphisms and relative degree casts -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.QuotientDuality

/-- The original equality-induced module isomorphism acts by the specified original relative degree cast.
Source: CategoryTheory.eqToIso; relativeHomologyDegreeCast. -/
theorem properCycle_relative_degree_iso_apply {P : TopPair.{0}} {i j : ℕ}
    (e : i = j) (z : RelativeHomology ℚ P i) :
    (eqToIso (congrArg (fun n => RelativeHomology ℚ P n) e)).hom.hom z =
      relativeHomologyDegreeCast e z := by
  subst j
  rfl

end HodgeLean.Foundations.QuotientDuality
