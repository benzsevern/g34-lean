module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothPolarisationArtinianDefs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_subsingleton_HSucc_of_forall_subsingleton_HSucc_baseChange_of_field
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_relativeGroupLaw_pullbackSnd_specMap_and_closedImmersionBySections

/-! # A2-W, S1-C4a bridge B1: vanishing of the polarization's higher Čech cohomology over a field (body)

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 (ℳ smooth), through S1-D2p.

- `polarisation_HSucc_subsingleton_field_target_holds` (B1, body): for a polarised abelian scheme `X` over a field `K`,
  every ordered-Čech group `Ȟ^{i+1}` of the polarization vanishes, on every ordered affine cover. Route: the base
  change of `X` to `K̄ = AlgebraicClosure K` is an abelian scheme over `K̄` with an invertible, very ample pullback of
  the polarization (FLT `exists_relativeGroupLaw_pullbackSnd_specMap_and_closedImmersionBySections`); there the FLT
  vanishing theorem over an algebraically closed field applies on the base-changed cover; FLT field descent
  (`subsingleton_HSucc_of_forall_subsingleton_HSucc_baseChange_of_field`) brings the vanishing back to `K`.
Claimed: the target itself, for all `g d n`, every field `K`, every cover and every degree `i + 1 ≥ 1`. Not claimed:
anything in degree 0.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- **S1-C4a bridge B1 (body).** The higher Čech cohomology of the polarization of a polarised abelian scheme over a
field vanishes on every ordered affine cover. Source: Mumford, *Abelian Varieties* (1970), §16, vanishing theorem, with
flat base change to an algebraic closure (citation not checked against the text); FLT port at 6e837e75,
`GoodReductionJacobian.AbelianSchemePropertyBundle.exists_relativeGroupLaw_pullbackSnd_specMap_and_closedImmersionBySections`,
`AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed` and
`AlgebraicGeometry.OModulePresheaf.subsingleton_HSucc_of_forall_subsingleton_HSucc_baseChange_of_field`. -/
theorem polarisation_HSucc_subsingleton_field_target_holds : polarisation_HSucc_subsingleton_field_target := by
  intro g d n K _ X 𝒰 i
  have : IsProper X.f := X.bundle.proper
  obtain ⟨LK, hAK, hinvK, hvaK⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_relativeGroupLaw_pullbackSnd_specMap_and_closedImmersionBySections
      X.L X.bundle X.pol X.pol_isInvertible X.pol_veryAmple (AlgebraicClosure K)
  exact AlgebraicGeometry.OModulePresheaf.subsingleton_HSucc_of_forall_subsingleton_HSucc_baseChange_of_field
    X.f 𝒰 X.pol (fun x => X.pol_isInvertible.exists_trivialization x) (AlgebraicClosure K)
    (fun j =>
      AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed
        (AlgebraicClosure K) _ LK hAK _ hinvK hvaK (𝒰.baseChange X.f (AlgebraicClosure K)) j)
    i

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
