module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularForgottenCocycleCycle

@[expose] public section

/-! # Evaluation of the actual forgotten singular cocycle
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual forgotten cycle still has the original singular cochain as its underlying section. -/
theorem singularForgottenCocycleCycle_iCycles (R : Type) [CommRing R] (Y : TopCat.{0}) (n : ℕ)
    (a : Cocycle R (TopCat.toSSet.obj Y) n) :
    ((((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
      (AlgebraicTopology.Singular.SingularCochainComplex R Y)).iCycles n)
        (singularForgottenCocycleCycle R Y n a) = a.1 := by
  let S := (AlgebraicTopology.Singular.SingularCochainComplex R Y).sc n
  let F := forget₂ (ModuleCat R) AddCommGrpCat
  let c := S.moduleCatCyclesIso.inv (singularCocycleKernel R Y n a)
  have hi : (S.mapCyclesIso F).inv ≫ (S.map F).iCycles = F.map S.iCycles := by
    rw [Iso.inv_comp_eq]
    exact (S.mapCyclesIso_hom_iCycles F).symm
  exact (ConcreteCategory.congr_hom hi c).trans
    (ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles (singularCocycleKernel R Y n a))

end HodgeLean.Foundations.Motives
