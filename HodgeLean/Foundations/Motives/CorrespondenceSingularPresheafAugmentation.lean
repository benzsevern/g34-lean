module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafComplex
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.Cochain

@[expose] public section

/-! # The actual constant augmentation of singular presheaf complexes
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The existing constant singular zero-cochains give an augmentation before sheafification. -/
def constantsToSingularCochainPresheafComplex (R : Type) [CommRing R] (Y : TopCat.{0}) :
    constantAdditivePresheafComplex Y (AddCommGrpCat.of R) ⟶
      AlgebraicTopology.Singular.singularCochainPresheafComplex R Y :=
  (CochainComplex.fromSingle₀Equiv (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y)
    (TopCat.Presheaf.const Y (AddCommGrpCat.of R))).symm
      ⟨AlgebraicTopology.Singular.constantsToSingularCochainZero R Y, by
        rw [AlgebraicTopology.Singular.singularCochainPresheafComplex_d]
        exact AlgebraicTopology.Singular.constantsToSingularCochainZero_comp_coboundary R Y⟩

end HodgeLean.Foundations.Motives
