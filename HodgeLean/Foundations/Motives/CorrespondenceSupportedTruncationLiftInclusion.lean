module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedTruncationLift

@[expose] public section

/-! # Recovery of actual maps after supported truncation factorization
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The supported truncation factorization recovers the literal original map under inclusion. -/
theorem supportedStupidTruncLift_inclusion {D I J : Type*} [Category* D]
    [HasZeroMorphisms D] [HasZeroObject D] {c : ComplexShape I} {c' : ComplexShape J}
    (K L : HomologicalComplex D c') (e : c.Embedding c')
    [e.IsTruncGE] [K.IsStrictlySupported e] (f : K ⟶ L) :
    supportedStupidTruncLift K L e f ≫ HomologicalComplex.stupidTruncInclusion L e = f := by
  change ((asIso (HomologicalComplex.stupidTruncInclusion K e)).inv ≫
      HomologicalComplex.stupidTruncMap f e) ≫ HomologicalComplex.stupidTruncInclusion L e = f
  rw [Category.assoc, HomologicalComplex.stupidTruncMap_comp_stupidTruncInclusion e f]
  exact (asIso (HomologicalComplex.stupidTruncInclusion K e)).inv_hom_id_assoc f

end HodgeLean.Foundations.Motives
