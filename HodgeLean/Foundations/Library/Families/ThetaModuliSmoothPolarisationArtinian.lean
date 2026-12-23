module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothPolarisationArtinianProofs

/-! # A2-W, S1-C4a bridge: the statements B1 and B2

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 (ℳ smooth), through S1-D2p.

The statements are the targets of `ThetaModuliSmoothPolarisationArtinianDefs`:
- `polarisation_HSucc_subsingleton_field` (B1): the higher Čech cohomology of the polarization of a polarised
  abelian scheme over any field vanishes;
- `polarisation_HSucc_subsingleton_artinian` (B2): over an Artinian local ring it vanishes once it vanishes on the
  closed fibres.
Together they give the hypothesis that S1-C4b and S1-D2p read at their base (`ThetaModuliSmoothPolarisationChecks`).
Claimed: the two statements, with bodies. Not claimed: anything in degree 0, or bases that are not Artinian local.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- **S1-C4a bridge B1.** The higher Čech cohomology of the polarization of a polarised abelian scheme over a field
vanishes on every ordered affine cover. Source: Mumford, *Abelian Varieties* (1970), §16, vanishing theorem, with flat
base change to an algebraic closure (citation not checked against the text); FLT port at 6e837e75,
`AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed` and
`AlgebraicGeometry.OModulePresheaf.subsingleton_HSucc_of_forall_subsingleton_HSucc_baseChange_of_field`. -/
theorem polarisation_HSucc_subsingleton_field : polarisation_HSucc_subsingleton_field_target :=
  polarisation_HSucc_subsingleton_field_aux

/-- **S1-C4a bridge B2.** Over an Artinian local ring, the higher Čech cohomology of the polarization vanishes once
it vanishes on every closed fibre. Source: Hartshorne, *Algebraic Geometry* (1977), §III.12, Thm. 12.11 (cohomology
and base change; the `𝔪`-adic filtration step, citation not checked against the text); FLT port at 6e837e75,
`AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback`. -/
theorem polarisation_HSucc_subsingleton_artinian : polarisation_HSucc_subsingleton_artinian_target :=
  polarisation_HSucc_subsingleton_artinian_aux

/- B1 and B2 together: over an Artinian local ring every higher group of the polarization vanishes. -/
example {g d n : ℕ} (T : Type) [CommRing T] [IsLocalRing T] [IsArtinianRing T]
    (X : PolarisedAbelianScheme g d n T) (𝒰 : X.A.OrderedAffineCover) (i : ℕ) :
    Subsingleton ((OModulePresheaf.ofModules X.f X.pol).HSucc 𝒰 i) :=
  polarisation_HSucc_subsingleton_artinian T X
    (fun X₀ _ 𝒰₀ j ↦ polarisation_HSucc_subsingleton_field (IsLocalRing.ResidueField T) X₀ 𝒰₀ j) 𝒰 i

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
