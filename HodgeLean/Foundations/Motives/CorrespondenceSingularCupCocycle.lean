module

public import HodgeLean.Foundations.Library.Singular.Cup

@[expose] public section

/-! # The actual Alexander--Whitney product of cocycles
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual cochain cup of two cocycles, with its differential computed by the Leibniz identity. -/
def singularCupCocycle (R : Type) [CommRing R] (Y : TopCat.{0}) (p q : ℕ)
    (a : Cocycle R (TopCat.toSSet.obj Y) p) (b : Cocycle R (TopCat.toSSet.obj Y) q) :
    Cocycle R (TopCat.toSSet.obj Y) (p + q) :=
  ⟨HodgeLean.Foundations.Singular.cupCochain Y p q a.1 b.1, by
    change coboundary R (p + q) _ = 0
    rw [HodgeLean.Foundations.Singular.coboundary_cupCochain,
      show coboundary R p a.1 = 0 from a.2,
      show coboundary R q b.1 = 0 from b.2]
    simp⟩

end HodgeLean.Foundations.Motives
