module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothDefs

/-! # A2-W, S1-C4a bridge: vanishing of the polarization's higher Čech cohomology over a field and over an Artinian
local base (target statements)

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 (ℳ smooth), through S1-D2p.

S1-C4a (`polarisation_HSucc_subsingleton_target`) is over `ℂ`. S1-C4b (`closedImmersionBySections_of_small_lift_target`)
reads the same vanishing for a polarised abelian scheme over `T' ⧸ I`, with `T'` an Artinian local ring, and S1-D2p
reads it over its `T`. Two target `Prop`s bridge the gap:
- `polarisation_HSucc_subsingleton_field_target` (B1): over any field `K` (base change to an algebraic closure, where
  the FLT port's very-ample vanishing theorem applies; at `K = ℂ` it is S1-C4a);
- `polarisation_HSucc_subsingleton_artinian_target` (B2): over an Artinian local ring, from the vanishing on the
  closed fibres (the `𝔪`-adic filtration of the polarization).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- S1-C4a bridge B1 target: the higher Čech cohomology of the polarization of a polarised abelian scheme over a field
vanishes on every ordered affine cover. Source: Mumford, *Abelian Varieties* (1970), §16, vanishing theorem, with flat
base change to an algebraic closure (citation not checked against the text); FLT port at 6e837e75,
`AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed` and
`AlgebraicGeometry.OModulePresheaf.subsingleton_HSucc_of_forall_subsingleton_HSucc_baseChange_of_field`. -/
def polarisation_HSucc_subsingleton_field_target : Prop :=
  ∀ {g d n : ℕ} (K : Type) [Field K] (X : PolarisedAbelianScheme g d n K) (𝒰 : X.A.OrderedAffineCover) (i : ℕ),
    Subsingleton ((OModulePresheaf.ofModules X.f X.pol).HSucc 𝒰 i)

/-- S1-C4a bridge B2 target: over an Artinian local ring `T`, the higher Čech cohomology of the polarization vanishes
once it vanishes on every closed fibre (every pullback of `X` along the residue map `T → κ(T)`). Source: Mumford,
*Abelian Varieties* (1970), §16 (vanishing on the closed fibre, citation not checked against the text); Hartshorne,
*Algebraic Geometry* (1977), §III.12, Thm. 12.11 (cohomology and base change; the `𝔪`-adic filtration step, citation
not checked against the text); FLT port at 6e837e75, `AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback`
(closed fibres exist). -/
def polarisation_HSucc_subsingleton_artinian_target : Prop :=
  ∀ {g d n : ℕ} (T : Type) [CommRing T] [IsLocalRing T] [IsArtinianRing T] (X : PolarisedAbelianScheme g d n T),
    (∀ (X₀ : PolarisedAbelianScheme g d n (IsLocalRing.ResidueField T)),
      PolarisedAbelianScheme.IsPullback (IsLocalRing.residue T) X X₀ →
      ∀ (𝒰₀ : X₀.A.OrderedAffineCover) (i : ℕ),
        Subsingleton ((OModulePresheaf.ofModules X₀.f X₀.pol).HSucc 𝒰₀ i)) →
    ∀ (𝒰 : X.A.OrderedAffineCover) (i : ℕ), Subsingleton ((OModulePresheaf.ofModules X.f X.pol).HSucc 𝒰 i)

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
