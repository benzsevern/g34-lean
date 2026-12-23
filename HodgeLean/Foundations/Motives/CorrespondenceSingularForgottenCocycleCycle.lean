module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularCocycleKernel
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-! # Actual singular cocycles after forgetting coefficients
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Forget the coefficient module structure on the actual cycle represented by a singular cocycle. -/
def singularForgottenCocycleCycle (R : Type) [CommRing R] (Y : TopCat.{0}) (n : ℕ)
    (a : Cocycle R (TopCat.toSSet.obj Y) n) :
    (((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
      (AlgebraicTopology.Singular.SingularCochainComplex R Y)).cycles n :=
  (((AlgebraicTopology.Singular.SingularCochainComplex R Y).sc n).mapCyclesIso
    (forget₂ (ModuleCat R) AddCommGrpCat)).inv
      (((AlgebraicTopology.Singular.SingularCochainComplex R Y).sc n).moduleCatCyclesIso.inv
        (singularCocycleKernel R Y n a))

end HodgeLean.Foundations.Motives
