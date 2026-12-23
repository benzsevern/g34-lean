module

public import HodgeLean.Foundations.Library.Singular.Cup

@[expose] public section

/-! # Actual ordinary singular cocycles in the short-complex kernel
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Regard an actual singular cocycle as an element of the ordinary cochain short-complex kernel. -/
def singularCocycleKernel (R : Type) [CommRing R] (Y : TopCat.{0}) (n : ℕ)
    (a : Cocycle R (TopCat.toSSet.obj Y) n) :
    LinearMap.ker ((AlgebraicTopology.Singular.SingularCochainComplex R Y).sc n).g.hom :=
  ⟨a.1, by
    change ((AlgebraicTopology.Singular.SingularCochainComplex R Y).d n
      ((ComplexShape.up ℕ).next n)).hom a.1 = 0
    rw [CochainComplex.next]
    exact a.2⟩

end HodgeLean.Foundations.Motives
