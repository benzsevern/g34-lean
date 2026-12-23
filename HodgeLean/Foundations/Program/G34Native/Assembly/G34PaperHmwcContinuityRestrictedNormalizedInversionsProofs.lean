module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Library.Families.WeilModuliU2LSteps

/-! # Normalized inversion on the symmetric HMWC restriction -/

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityRestrictedNormalizedInversionsProofs

open G34PaperHmwcContinuity

set_option maxHeartbeats 400000 in
/-- The polarization on the symmetric affine restriction has an inversion normalized at zero.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369
(checked against source). -/
public theorem normalizedInversion_of_symmetricRestriction : RestrictedNormalizedInversions := by
  intro n hn C U D R
  let X := R.family.X
  let z := X.L.one (𝟙 (Spec R.family.S))
  let neg := Polarisation.negMor X.f X.L
  have hz : z.1 ≫ neg = z.1 := by
    have hcomp : schemeHomOverComp z.1 z.2 (Polarisation.idPt X.f) = z :=
      Subtype.ext (Category.comp_id _)
    have hinv : X.L.inv (𝟙 _) z = z := by
      letI := X.L.pointGroup (𝟙 (Spec R.family.S))
      exact inv_one
    have h := WeilModuliU2LSteps.inv_natural X.L X.f (𝟙 _) z.1 z.2 (Polarisation.idPt X.f)
    rw [hcomp, hinv] at h
    exact congrArg Subtype.val h
  letI : IsIso (pushforwardUnit X.f) := framedAffine_pushforwardUnit_isIso R.family
  obtain ⟨N, _, _⟩ := existsUnique_normalizedInversion_of_locIsoOnBase
    X.f (lineOfInvertible X.pol_isInvertible) neg (Polarisation.negMor_over X.f X.L)
    z.1 z.2 hz R.symmetric
  exact ⟨N⟩

#print axioms normalizedInversion_of_symmetricRestriction

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityRestrictedNormalizedInversionsProofs
