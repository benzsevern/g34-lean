module

public import HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.Constant
public import Mathlib.Algebra.Homology.Single

@[expose] public section

/-! # The actual constant additive presheaf in degree zero
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- The actual constant presheaf concentrated in cohomological degree zero. -/
def constantAdditivePresheafComplex (Y : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ :=
  (CochainComplex.single₀ (TopCat.Presheaf AddCommGrpCat.{0} Y)).obj (TopCat.Presheaf.const Y A)

end HodgeLean.Foundations.Motives
