module

public import HodgeLean.Foundations.Program.G34Native.BoundaryUniversalFamily
public import HodgeLean.Foundations.Library.Families.ThetaAmpleCube

/-! # The normalized reference factor on a G34 period fibre -/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Papers
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Program.G34Native.G34ReferenceThetaFactor

local notation "fibre[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)

/-- On the specified G34 fibre, the analytified projective coordinate sections in the given
reference presentation are the cubic theta basis under the prescribed translated cover.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.1 and Cor. 4.5.3
(checked against source). -/
def ReferenceThetaFactorIdentification (m : wtr_Domain 4) (u : MarkedUniformization fibre[m])
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (a : b5_V (Fin u.rank → ℤ) u.filtration)
    (e : fibre[m] ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
    {M : fibre[m].left.Modules} (P : M.ProjPresentation fibre[m].hom n) : Prop :=
  (∀ z, Point.map e.hom (u.cover (z + a)) =
    b5_thetaCover (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ z) ∧
  P.toProj = e.hom.left ≫ thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ b ∧
  Nonempty (ReferenceFactorCoordinates fibre[m] u Q a b P)

end HodgeLean.Foundations.Program.G34Native.G34ReferenceThetaFactor

#print axioms HodgeLean.Foundations.Program.G34Native.G34ReferenceThetaFactor.ReferenceThetaFactorIdentification
