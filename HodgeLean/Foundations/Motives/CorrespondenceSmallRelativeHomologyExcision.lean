module

public import HodgeLean.Adapters.CycleClassDivisorProduct3Construction

@[expose] public section

/-! # Original excision comparison on complement-small homology
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original small-relative chain comparison induces the actual excision
isomorphism on homology.
Source: Hatcher, Algebraic Topology, §2.1, subdivision and excision. -/
def smallRelativeHomologyExcision (X : TopCat.{0}) (S T : Set X)
    (hS : IsClosed S) (hT : IsClosed T) (n : ℕ) :
    (ccm14_smallRelativeComplex X S T).homology n ≃ₗ[ℚ]
      RelativeHomology ℚ (TopPair.ofSubset (X := X) (S ∩ T)ᶜ) n := by
  letI := ccm14_relativeComparison_quasiIso X S T hS hT
  exact (asIso (HomologicalComplex.homologyMap (ccm14_relativeComparison X S T) n)).toLinearEquiv

/-- The original supported dual transport evaluates by the inverse of the
original excision isomorphism on homology.
Source: Hatcher, Algebraic Topology, §3.1, evaluation naturality. -/
theorem smallRelative_dualTransport_evaluation (X : TopCat.{0}) (S T : Set X)
    (hS : IsClosed S) (hT : IsClosed T) (n : ℕ)
    (a : (ccm15_smallDual X S T n).homology)
    (z : RelativeHomology ℚ (TopPair.ofSubset (X := X) (S ∩ T)ᶜ) n) :
    relativeCohomologyEquivDualHomology ℚ (TopPair.ofSubset (X := X) (S ∩ T)ᶜ) n
      (ccm15_dualTransport X S T hS hT n a) z =
      ((ccm14_smallRelativeComplex X S T).sc n).linearDualHomologyEquiv a
        ((smallRelativeHomologyExcision X S T hS hT n).symm z) := by
  let K := ccm14_smallRelativeComplex X S T
  let f := ccm14_relativeComparison X S T
  letI := ccm14_relativeComparison_quasiIso X S T hS hT
  letI := ccm15_dualComparison_quasiIso_aux X S T hS hT
  let E := (ShortComplex.homologyMapIso (HomologicalComplex.linearDualCochainComplexScIso K n)).toLinearEquiv
  let b := E.symm a
  let β := ccm15_dualTransport X S T hS hT n a
  have hb : HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap f) n β = b := by
    change (asIso (HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap f) n)).hom
      ((asIso (HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap f) n)).inv b) = b
    exact ConcreteCategory.congr_hom (asIso
      (HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap f) n)).inv_hom_id b
  have he : HomologicalComplex.linearDualHomologyEquiv K n b =
      (K.sc n).linearDualHomologyEquiv a := by
    change (K.sc n).linearDualHomologyEquiv (E (E.symm a)) = _
    rw [LinearEquiv.apply_symm_apply]
  have hn := HomologicalComplex.linearDualHomologyEquiv_naturality f n β
    ((smallRelativeHomologyExcision X S T hS hT n).symm z)
  rw [hb, he] at hn
  have hz : HomologicalComplex.homologyMap f n
      ((smallRelativeHomologyExcision X S T hS hT n).symm z) = z :=
    (smallRelativeHomologyExcision X S T hS hT n).apply_symm_apply z
  rw [hz] at hn
  exact hn.symm

#print axioms smallRelativeHomologyExcision
#print axioms smallRelative_dualTransport_evaluation
end HodgeLean.Foundations.Motives
