module

public import HodgeLean.Foundations.Program.PrymFamilyCentre
public import HodgeLean.Foundations.Program.PrymFamilyPositivity

@[expose] public section

/-! # Polarization of a theta model with a quadratic operator -/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program.G34Native
variable (L : Type) [AddCommGroup L] [Module.Finite ℤ L] [Module.Free ℤ L]
  (F : Submodule ℂ (ℂ ⊗[ℤ] L)) (hF : b2_IsWeightOne L F)
  (Q : LinearMap.BilinForm ℤ L) (hQ : b2_IsRiemannForm L F Q)
  (φ : L →+ L) (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
  (hφ : F ≤ F.comap (b2_cplxMap φ))

/-- Nondegeneracy of the original restricted form on its theta model.
Source: Birkenhake–Lange, §§4.1–4.2; `b2_abelian_nondegenerate`. -/
theorem thetaFactor_nondegenerate :
    let X := b63g2_sixfold L F hF Q hQ φ hsq hφ
    IsNondegenerate (polarizationVec (torusCohomology_cupProductOf X.X) X.pol) := by
  dsimp only [b63g2_sixfold]
  letI := b5_groupObj L F hF Q hQ
  letI : IsIntegral (b5_model L F hF Q).left := b5_integral L F hF Q hQ
  letI := b5_smooth L F hF Q hQ
  letI := b5_projective L F hF Q hQ
  exact b2_abelian_nondegenerate (b5_model L F hF Q)
    (b63g_modelForm L F hF Q hQ) (b63g_modelForm_riemann L F hF Q hQ)

/-- Positivity of the original restricted form on its theta model.
Source: Birkenhake–Lange, §§4.1–4.2; `b63g4_abelian_positive`. -/
theorem thetaFactor_positive :
    let X := b63g2_sixfold L F hF Q hQ φ hsq hφ
    ∀ h : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf X.X) X.pol),
      PolarizationPositive (finiteBetti_abelian X.X) (spec_bettiDeRhamIso_abelian X.X)
        (hodgeDecomposition_of_abelian X.X) (torusCohomology_cupProductOf X.X) h := by
  dsimp only [b63g2_sixfold]
  intro h
  letI := b5_groupObj L F hF Q hQ
  letI : IsIntegral (b5_model L F hF Q).left := b5_integral L F hF Q hQ
  letI := b5_smooth L F hF Q hQ
  letI := b5_projective L F hF Q hQ
  exact b63g4_abelian_positive (b5_model L F hF Q)
    (b63g_modelForm L F hF Q hQ) (b63g_modelForm_riemann L F hF Q hQ)

end HodgeLean.Foundations.Program.G34Native
