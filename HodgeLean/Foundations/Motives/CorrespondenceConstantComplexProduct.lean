module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantComplexProductComponent

@[expose] public section

/-! # Actual multiplication of constant degree-zero presheaf complexes
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Actual constant multiplication as a map from the original total tensor complex. -/
def constantPresheafComplexProduct (R : Type) [CommRing R] (Y : TopCat.{0}) :
    additiveTensorPresheafComplex Y (constantAdditivePresheafComplex Y (AddCommGrpCat.of R))
      (constantAdditivePresheafComplex Y (AddCommGrpCat.of R)) ⟶
    constantAdditivePresheafComplex Y (AddCommGrpCat.of R) :=
  (CochainComplex.toSingle₀Equiv _ (TopCat.Presheaf.const Y (AddCommGrpCat.of R))).symm
    (constantPresheafComplexProductComponent R Y)

end HodgeLean.Foundations.Motives
