module

public import HodgeLean.Papers.G34.Assembly.G34TheoremASkeletonProofs

/-! # G34 Theorem A

The final statement of Theorem A under its public name. The witness is assembled in
`HodgeLean.Papers.G34.Assembly.G34TheoremASkeletonProofs`.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Papers.G34.G34TheoremA

/-- G34 Theorem A for every split polarized abelian eightfold of Weil type for Q(sqrt -3): the
Weil classes are algebraic.
Source: G34 v1.5 (21 October 2026), Theorem A (TeX env theoremA, lines 77-79). -/
theorem g34_theoremA (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    G34TheoremAStatement X :=
  G34TheoremASkeleton.theoremA_skeleton X

#print axioms HodgeLean.Papers.G34.G34TheoremA.g34_theoremA

end HodgeLean.Papers.G34.G34TheoremA
