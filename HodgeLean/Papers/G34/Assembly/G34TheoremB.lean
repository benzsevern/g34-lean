module

public import HodgeLean.Papers.G34.Assembly.G34TheoremASkeleton
public import HodgeLean.Foundations.Program.G34TheoremBFromA

/-! # G34 Theorem B from Theorem A

The implication from global Theorem A is applied to the level-three witness.
-/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Program

namespace HodgeLean.Papers.G34.G34TheoremB

/-- G34 Theorem B for every polarized abelian sixfold of Weil type for Q(sqrt -3): the
implication `g34f_theoremB_of_theoremA` applied to `theoremA_skeleton`.
Source: G34 v1.5 (21 October 2026), Theorem B (TeX env theoremB, lines 81-83) and
Proposition 10.2 (`prop:compensation`, lines 570-572). -/
theorem g34_theoremB (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] :
    G34TheoremBStatement A :=
  g34f_theoremB_of_theoremA A (fun X _ _ _ _ _ => G34TheoremASkeleton.theoremA_skeleton X)

#print axioms HodgeLean.Papers.G34.G34TheoremB.g34_theoremB

end HodgeLean.Papers.G34.G34TheoremB
