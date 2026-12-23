module

public import HodgeLean.Foundations.Program.H11PrintedG34
public import HodgeLean.Papers.G34.Assembly.G34TheoremB

/-! # G34 Theorem C with the Theorem B input supplied

`h11s_g34_theoremC` takes G34 Theorem B for `A` as a binder. Here `g34_theoremB A` supplies it, so the
remaining binders are the paper's hypotheses on the sixfold and the power data of `A^r`.
The Hodge-group hypothesis is the Lie-algebra equality `HodgeLieIsGk`. That a very general sixfold of
Weil type satisfies it is not claimed.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Symplectic
open HodgeLean.Adapters HodgeLean.Foundations.Program

namespace HodgeLean.Papers.G34.G34TheoremC

/-- G34 Theorem C: let `A` be a polarized abelian sixfold of Weil type for `ℚ(√-3)` whose Hodge
group is `SU_H`. Then every Hodge class on every power `Y = A^r` is algebraic. The `ℚ(√-3)`-action is
`θ` with `θ(u)² = -3`, the polarization is `pol` with `hη`, `hRos` and `hPos`, the Hodge-group
hypothesis is `hGk`, and `P` presents `Y` as the `r`-th power of `A`.
Source: G34 v1.5 (21 October 2026), Theorem C (TeX env theoremC, lines 85-87), from Theorem B (TeX env
theoremB, lines 81-83) and Theorem 11.2 (`thm:powers`, lines 614-616) with n = 3. -/
theorem g34_theoremC (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A] [IsIntegral A.left]
    [Smooth A.hom] [IsProjective A.hom]
    {L : Type*} [Field L] [Algebra ℚ L]
    {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] {r : ℕ}
    (θ : L →ₐ[ℚ] AbelianEnd0 A) (u : L)
    (hu : u ^ 2 = -algebraMap ℚ L 3) (hL : Algebra.adjoin ℚ {u} = ⊤) (pol : HQ A 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hRos : IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf A) pol) (pwAction A θ u))
    (hGk : letI := (finiteBetti_abelian A).finite 1
      HodgeLieIsGk (abelianWeightOneHodgeStructure A).H
        (abelianWeightOneHodgeStructure A).isInternal
        (polarizationForm (torusCohomology_cupProductOf A) hη) (pwActionRange A θ)
        (pwAction A θ u))
    (hPos : PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hη)
    (hDim : TopologicalSpace.dim A.left = 6)
    (P : AbelianPowerData A Y r) :
    ∀ p : ℕ, Hdg^p(Y; ℚ) ≤ algebraicCycleClassSpan Y p :=
  G32Native.h11s_g34_theoremC A (G34TheoremB.g34_theoremB A) θ u hu hL pol hη hRos hGk hPos hDim P

#print axioms HodgeLean.Papers.G34.G34TheoremC.g34_theoremC

end HodgeLean.Papers.G34.G34TheoremC
