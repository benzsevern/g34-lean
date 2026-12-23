module

public import HodgeLean.Foundations.Motives.CorrespondenceCupCapEvaluation
public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.Cap.Relative

@[expose] public section

/-! # The actual cap product on standard singular cohomology
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Transport the constructed singular cap product through the original
cochain-cohomology comparison.
Source: `AlgebraicTopology.Singular.capCohomologyLinear` and `cochainCohomologyEquiv`. -/
def singularCohomologyCap (R : Type) [CommRing R] (Y : TopCat.{0}) (p q : ℕ) :
    Cohomology R Y p →ₗ[R] (Homology R Y (p + q) →ₗ[R] Homology R Y q) :=
  (AlgebraicTopology.Singular.capCohomologyLinear R Y p q).comp
    (cochainCohomologyEquiv R Y p).symm.toLinearMap

/-- On a represented class, standard singular cap is the actual cocycle cap. -/
theorem singularCohomologyCap_on_class {R : Type} [CommRing R]
    (Y : TopCat.{0}) (p q : ℕ) (φ : Cocycle R (TopCat.toSSet.obj Y) p) :
    singularCohomologyCap R Y p q (Singular.cohomologyClass Y p φ) =
      AlgebraicTopology.Simplicial.capHomologyMap R p q φ.1 φ.2 := by
  let K := SingularChainComplex R Y
  let T := (K.sc p).linearDual
  let φ' : LinearMap.ker T.g.hom := ⟨φ.1, by
    change ((K.sc p).f.hom.dualMap) φ.1 = 0
    change ((K.d ((ComplexShape.down ℕ).prev p) p).hom.dualMap) φ.1 = 0
    rw [ChainComplex.prev]
    exact φ.2⟩
  change AlgebraicTopology.Simplicial.capCohomologyLinear R p q
    ((cochainCohomologyEquiv R Y p).symm
      ((cochainCohomologyEquiv R Y p)
        (T.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk φ')))) = _
  rw [LinearEquiv.symm_apply_apply]
  erw [AlgebraicTopology.Simplicial.capCohomologyLinear_on_cycle]
  rfl

/-- Cup evaluation agrees with standard singular cap on arbitrary classes. -/
theorem singular_cup_cap_evaluation_classes {R : Type} [Field R]
    (Y : TopCat.{0}) (p q : ℕ) (a : Cohomology R Y p) (b : Cohomology R Y q)
    (w : Homology R Y (p + q)) :
    cohomologyEquivDualHomology R Y (p + q) (Singular.cup Y rfl a b) w =
      cohomologyEquivDualHomology R Y q b (singularCohomologyCap R Y p q a w) := by
  obtain ⟨φ, rfl⟩ := Singular.cohomologyClass_surjective Y p a
  obtain ⟨ψ, rfl⟩ := Singular.cohomologyClass_surjective Y q b
  rw [singularCohomologyCap_on_class]
  exact singular_cup_cap_evaluation_homology Y p q φ ψ w

/-- Cup evaluation with an explicit equality of total degrees. -/
theorem singular_cup_cap_evaluation_indexed {R : Type} [Field R]
    (Y : TopCat.{0}) (p q k : ℕ) (h : p + q = k)
    (a : Cohomology R Y p) (b : Cohomology R Y q) (w : Homology R Y k) :
    cohomologyEquivDualHomology R Y k (Singular.cup Y h a b) w =
      cohomologyEquivDualHomology R Y q b
        (singularCohomologyCap R Y p q a
          ((eqToIso (congrArg (fun m => Homology R Y m) h.symm)).hom w)) := by
  subst k
  exact singular_cup_cap_evaluation_classes Y p q a b w

#print axioms singular_cup_cap_evaluation_indexed
#print axioms singular_cup_cap_evaluation_classes
#print axioms singularCohomologyCap_on_class
end HodgeLean.Foundations.Motives
