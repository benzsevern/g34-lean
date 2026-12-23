module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafSectionHypercohomologyClass
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupCocycle
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.Cochain

@[expose] public section

/-! # Actual singular cocycle classes after sheafification
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual edge class of a singular cocycle on the top open subset. -/
def singularPresheafCocycleClass (X : Over (Spec ↧ℂ)) (R : Type) [CommRing R] (n : ℕ)
    (a : Cocycle R (TopCat.toSSet.obj ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj ⊤)) n) :
    ℍ^(n : ℤ)(X; ((additiveSheafificationComplexFunctor _).obj
      (AlgebraicTopology.Singular.singularCochainPresheafComplex R (TopCat.of (ComplexPoint X)))).extend
        ComplexShape.embeddingUpNat) :=
  presheafSectionHypercohomologyClass X
    (AlgebraicTopology.Singular.singularCochainPresheafComplex R (TopCat.of (ComplexPoint X))) n a.1 (by
      rw [AlgebraicTopology.Singular.singularCochainPresheafComplex_d]
      exact a.2)

end HodgeLean.Foundations.Motives
