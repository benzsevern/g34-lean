module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularCochainProductDegree

@[expose] public section

/-! # Naturality of indexed Alexander--Whitney multiplication
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Indexed Alexander--Whitney multiplication follows actual continuous pullback. -/
theorem singularCochainProductOf_naturality (R : Type) [CommRing R]
    {Y Z : TopCat.{0}} (f : Z ⟶ Y) {p q k : ℕ} (h : p + q = k)
    (a : Cochain R (TopCat.toSSet.obj Y) p) (b : Cochain R (TopCat.toSSet.obj Y) q) :
    cochainMap R (TopCat.toSSet.map f) k (singularCochainProductOf R Y h a b) =
      singularCochainProductOf R Z h (cochainMap R (TopCat.toSSet.map f) p a)
        (cochainMap R (TopCat.toSSet.map f) q b) := by
  subst k
  exact HodgeLean.Foundations.Singular.cupCochain_naturality Y f p q a b

end HodgeLean.Foundations.Motives
