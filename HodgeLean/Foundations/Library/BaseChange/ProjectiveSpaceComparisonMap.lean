module

public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

@[expose] public section

/-! # The canonical comparison with projective space defined by base change -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type u) [CommRing R] (n : ℕ)

/-- Coefficient extension from the lifted integers uses the original integer cast. -/
def integerCoefficientAlgebra : Algebra (ULift.{u} ℤ) R :=
  ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra

/-- The canonical comparison goes from the polynomial construction to the
pullback construction, retaining the original structure map.
Source: Hartshorne, Algebraic Geometry, II.3, base change of projective space. -/
def projectiveSpaceComparison :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ⟶
      ProjectiveSpace (Fin (n + 1)) (Spec (.of R)) := by
  letI := integerCoefficientAlgebra R
  exact pullback.lift (π R n) (map (ULift.{u} ℤ) R n)
    (terminal.hom_ext _ _)

/-- The comparison is over the original coefficient spectrum. -/
@[reassoc] theorem projectiveSpaceComparison_toBase :
    projectiveSpaceComparison R n ≫
      ProjectiveSpace.toBase (Fin (n + 1)) (Spec (.of R)) = π R n := by
  exact pullback.lift_fst _ _ _

/-- The second projection is precisely coefficient extension on Proj. -/
theorem projectiveSpaceComparison_snd :
    projectiveSpaceComparison R n ≫
      pullback.snd (terminal.from (Spec (.of R)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule
          (Fin (n + 1)) (ULift.{u} ℤ)))) =
      @map (ULift.{u} ℤ) _ R _ (integerCoefficientAlgebra R) n := by
  exact pullback.lift_snd _ _ _

#print axioms integerCoefficientAlgebra
#print axioms projectiveSpaceComparison
#print axioms projectiveSpaceComparison_toBase
#print axioms projectiveSpaceComparison_snd
end AlgebraicGeometry.ProjSpace
