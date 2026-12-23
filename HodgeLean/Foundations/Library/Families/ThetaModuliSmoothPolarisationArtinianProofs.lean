module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothPolarisationArtinianDefs
public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothPolarisationFieldBody
public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothPolarisationArtinianBody

/-! # A2-W, S1-C4a bridge: proofs (B1, B2)

Bodies of the statements in `ThetaModuliSmoothPolarisationArtinian.lean`: vanishing of the polarization's higher
Čech cohomology over a field (B1) and over an Artinian local base from its closed fibres (B2). Their statements are the
targets of `ThetaModuliSmoothPolarisationArtinianDefs`. The bodies
live in `ThetaModuliSmoothPolarisationFieldBody` (B1) and `ThetaModuliSmoothPolarisationArtinianBody` (B2).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- Proof of `polarisation_HSucc_subsingleton_field`. Source: Mumford, *Abelian Varieties* (1970), §16, vanishing
theorem, with flat base change to an algebraic closure (citation not checked against the text); FLT port at 6e837e75,
`AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed` and
`AlgebraicGeometry.OModulePresheaf.subsingleton_HSucc_of_forall_subsingleton_HSucc_baseChange_of_field`. -/
theorem polarisation_HSucc_subsingleton_field_aux : polarisation_HSucc_subsingleton_field_target :=
  polarisation_HSucc_subsingleton_field_target_holds

/-- Proof of `polarisation_HSucc_subsingleton_artinian`. Source: Hartshorne, *Algebraic Geometry* (1977),
§III.12, Thm. 12.11 (cohomology and base change; the `𝔪`-adic filtration step, citation not checked against
the text). -/
theorem polarisation_HSucc_subsingleton_artinian_aux : polarisation_HSucc_subsingleton_artinian_target :=
  polarisation_HSucc_subsingleton_artinian_target_holds

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
