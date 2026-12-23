module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorLift
public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafComplex
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section

/-! # Multiplication of actual constant additive presheaves
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Ring multiplication on constants gives the actual integer tensor presheaf multiplication. -/
def constantAdditivePresheafProduct (R : Type) [CommRing R] (Y : TopCat.{0}) :
    additiveTensorPresheaf (TopCat.Presheaf.const Y (AddCommGrpCat.of R))
      (TopCat.Presheaf.const Y (AddCommGrpCat.of R)) ⟶
    TopCat.Presheaf.const Y (AddCommGrpCat.of R) :=
  additiveTensorPresheafLift _ _ _ (fun _ => LinearMap.mul ℤ R) (fun _ _ _ => rfl)

end HodgeLean.Foundations.Motives
