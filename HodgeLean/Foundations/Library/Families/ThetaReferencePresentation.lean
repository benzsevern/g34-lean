module

public import HodgeLean.Foundations.Library.Families.ThetaReferencePresentationProofs

/-! # Analytic coordinates for the reference theta presentation

The comparison follows from the translated cover equation and the scheme map
equation for the presented line. -/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

/-- A presentation inducing the theta-basis map has reference factor coordinates
taking its actual coordinate sections to the chosen cube theta basis.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3,
§§3.2 and 4.1, and Cor. 4.5.3 (checked against source). -/
theorem referenceFactorCoordinates_of_thetaPresentation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (a : b5_V (Fin u.rank → ℤ) u.filtration)
    (e : X ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
    {M : X.left.Modules} (P : M.ProjPresentation X.hom n)
    (he : ∀ z, Point.map e.hom (u.cover (z + a)) =
      b5_thetaCover (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ z)
    (hP : P.toProj = e.hom.left ≫
      thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ b) :
    Nonempty (ReferenceFactorCoordinates X u Q a b P) :=
  ThetaReferencePresentationProofs.referenceFactorCoordinates_of_thetaPresentation_aux X u Q hQ a e b P he hP

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.referenceFactorCoordinates_of_thetaPresentation
