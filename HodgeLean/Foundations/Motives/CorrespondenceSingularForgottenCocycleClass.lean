module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularForgottenCocycleCycle
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCocycleKernelClass
public import HodgeLean.Foundations.Motives.CorrespondencePreservedHomologyCycleProjection

@[expose] public section

/-! # Normalization of actual singular classes after forgetting coefficients
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual forgetful homology comparison takes the retained singular class to its additive cycle class. -/
theorem singularForgottenCocycleCycle_class (R : Type) [CommRing R] (Y : TopCat.{0}) (n : ℕ)
    (a : Cocycle R (TopCat.toSSet.obj Y) n) :
    (((AlgebraicTopology.Singular.SingularCochainComplex R Y).sc n).mapHomologyIso
      (forget₂ (ModuleCat R) AddCommGrpCat)).inv
        (HodgeLean.Foundations.Singular.cohomologyClass Y n a) =
    ((((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
      (AlgebraicTopology.Singular.SingularCochainComplex R Y)).homologyπ n)
        (singularForgottenCocycleCycle R Y n a) := by
  let S := (AlgebraicTopology.Singular.SingularCochainComplex R Y).sc n
  let F := forget₂ (ModuleCat R) AddCommGrpCat
  let c := S.moduleCatCyclesIso.inv (singularCocycleKernel R Y n a)
  have hc := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_π (singularCocycleKernel R Y n a)
  have hp := ConcreteCategory.congr_hom (preservedHomologyIso_inv_cycleProjection F S) c
  rw [singularCohomologyClass_eq_kernelClass]
  exact (congrArg (S.mapHomologyIso F).inv hc.symm).trans hp

end HodgeLean.Foundations.Motives
