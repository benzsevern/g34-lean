module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularTopOpenCocycle
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupCocycle

@[expose] public section

/-! # The actual cup cocycle under the top-open identification
-/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The canonical top-open identification takes the actual cup cocycle to the cup of the identified cocycles. -/
theorem singularTopOpenCocycle_cup (R : Type) [CommRing R] (Y : TopCat.{0}) (p q : ℕ)
    (a : Cocycle R (TopCat.toSSet.obj Y) p) (b : Cocycle R (TopCat.toSSet.obj Y) q) :
    singularTopOpenCocycle R Y (p + q) (singularCupCocycle R Y p q a b) =
      singularCupCocycle R ((Opens.toTopCat Y).obj ⊤) p q
        (singularTopOpenCocycle R Y p a) (singularTopOpenCocycle R Y q b) := by
  apply Subtype.ext
  exact HodgeLean.Foundations.Singular.cupCochain_naturality Y (Opens.inclusionTopIso Y).hom p q a.1 b.1

end HodgeLean.Foundations.Motives
