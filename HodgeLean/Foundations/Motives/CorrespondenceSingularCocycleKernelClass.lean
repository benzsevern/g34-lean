module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularCocycleKernel
public import HodgeLean.Foundations.Motives.CorrespondenceModuleCocycleHomologyMap

@[expose] public section

/-! # Normalization of actual singular cocycle classes in ordinary cochain homology
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained singular cocycle class is the quotient class in the ordinary cochain short complex. -/
theorem singularCohomologyClass_eq_kernelClass (R : Type) [CommRing R] (Y : TopCat.{0}) (n : ℕ)
    (a : Cocycle R (TopCat.toSSet.obj Y) n) :
    HodgeLean.Foundations.Singular.cohomologyClass Y n a =
      ((AlgebraicTopology.Singular.SingularCochainComplex R Y).sc n).moduleCatHomologyIso.inv.hom
        (Submodule.Quotient.mk (singularCocycleKernel R Y n a)) := by
  let D := ((AlgebraicTopology.Singular.SingularChainComplex R Y).sc n).linearDual
  let da : LinearMap.ker D.g.hom := ⟨a.1, by
    change (((AlgebraicTopology.Singular.SingularChainComplex R Y).sc n).f.hom.dualMap) a.1 = 0
    change (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)).d
      ((ComplexShape.down ℕ).prev n) n).hom.dualMap a.1 = 0
    rw [ChainComplex.prev]
    exact a.2⟩
  let e := HomologicalComplex.linearDualCochainComplexScIso
    (AlgebraicTopology.Singular.SingularChainComplex R Y) n
  change (ShortComplex.homologyMap e.inv).hom
    (D.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk da)) = _
  exact moduleShortComplex_homologyMap_class e.inv da (singularCocycleKernel R Y n a) rfl

end HodgeLean.Foundations.Motives
