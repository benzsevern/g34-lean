module

public import HodgeLean.Foundations.Library.Singular.Cup
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction

@[expose] public section

/-! # Actual singular cocycles on the top open subset
-/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Restrict an actual singular cocycle along the canonical inclusion of the top open subset. -/
def singularTopOpenCocycle (R : Type) [CommRing R] (Y : TopCat.{0}) (n : ℕ)
    (a : Cocycle R (TopCat.toSSet.obj Y) n) :
    Cocycle R (TopCat.toSSet.obj ((Opens.toTopCat Y).obj ⊤)) n :=
  ⟨cochainMap R (TopCat.toSSet.map (Opens.inclusionTopIso Y).hom) n a.1, by
    have h := ConcreteCategory.congr_hom
      ((AlgebraicTopology.Singular.singularCochainComplexMap R (Opens.inclusionTopIso Y).hom).comm
        n (n + 1)) a.1
    change coboundary R n (cochainMap R (TopCat.toSSet.map (Opens.inclusionTopIso Y).hom) n a.1) =
      cochainMap R (TopCat.toSSet.map (Opens.inclusionTopIso Y).hom) (n + 1) (coboundary R n a.1) at h
    rw [show coboundary R n a.1 = 0 from a.2, map_zero] at h
    exact h⟩

end HodgeLean.Foundations.Motives
