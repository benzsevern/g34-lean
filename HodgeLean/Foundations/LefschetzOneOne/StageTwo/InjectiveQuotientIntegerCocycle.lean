module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.InjectiveQuotientClosedOne

@[expose] public section

/-! The actual injective quotient cocycle in the integer-indexed coefficient model. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The specified degree-one injective quotient map, transported by the canonical extension term isomorphism.
Source: Mathlib HomologicalComplex.extendXIso; Weibel, An Introduction to Homological Algebra, §2.3. -/
def injectiveQuotientIntegerOne (T : TopCat.{0}) :
    (injectiveZeroQuotientSequence T).X₃ ⟶ (rationalConstantInjectiveComplex T).X 1 :=
  injectiveZeroQuotientToOne T ≫
    ((TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).cocomplex.extendXIso
      ComplexShape.embeddingUpNat (i := 1) rfl).inv

/-- The integer-indexed injective quotient map is killed by the next literal resolution differential.
Source: Mathlib HomologicalComplex.extend_d_eq and HomologicalComplex.d_comp_d. -/
theorem injectiveQuotientIntegerOne_cycle (T : TopCat.{0}) :
    injectiveQuotientIntegerOne T ≫ (rationalConstantInjectiveComplex T).d 1 2 = 0 := by
  let K := (TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).cocomplex
  have hw : injectiveZeroQuotientToOne T ≫ K.d 1 2 = 0 := by
    haveI : Epi (injectiveZeroQuotientSequence T).g :=
      (injectiveZeroQuotient_shortExact T).epi_g
    apply (cancel_epi (injectiveZeroQuotientSequence T).g).mp
    rw [← Category.assoc, injectiveZeroQuotient_comp_one, comp_zero]
    exact K.d_comp_d 0 1 2
  change (injectiveZeroQuotientToOne T ≫
    (K.extendXIso ComplexShape.embeddingUpNat (i := 1) rfl).inv) ≫
      (K.extend ComplexShape.embeddingUpNat).d 1 2 = 0
  rw [K.extend_d_eq ComplexShape.embeddingUpNat (i := 1) (j := 2) (i' := 1) (j' := 2) rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hw, zero_comp]

#print axioms injectiveQuotientIntegerOne_cycle
#print axioms injectiveQuotientIntegerOne
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
