module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularCochainProductDegree

@[expose] public section

/-! # Degree transport for actual Alexander--Whitney multiplication
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Indexed multiplication agrees with the original product transported by the actual chain degree isomorphism. -/
theorem singularCochainProductOf_eq_comp (R : Type) [CommRing R] (Y : TopCat.{0})
    {p q k : ℕ} (h : p + q = k)
    (a : Cochain R (TopCat.toSSet.obj Y) p) (b : Cochain R (TopCat.toSSet.obj Y) q) :
    singularCochainProductOf R Y h a b =
      (HodgeLean.Foundations.Singular.cupCochain Y p q a b).comp
        (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)).XIsoOfEq h.symm).hom.hom := by
  subst k
  rfl

end HodgeLean.Foundations.Motives
