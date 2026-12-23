module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.FLTComplexAdaptersProofs

public section

/-! # Adapters for complex FLT polarised abelian schemes (B1, B1', B4b)

Implication from the fields of an FLT `PolarisedAbelianScheme g d n ℂ` to the instances and hypotheses
that main's complex-analytic library asks of `X := Over.mk Y.f`.

Claimed:
* B1: `isIntegral_left` and `isProjective_hom`, global `Prop` instances for `Over.mk Y.f`, and the
  instance `smooth_hom`, the bundle's smoothness field;
* B1': `isAmpleBySections_pol`, the polarisation is ample by sections (with exponent `1`);
* B4b: `markedUniformization_cover`, the cover of main's exponential marking is the exponential map
  read in linear coordinates that send the marked lattice into the period lattice.

Not claimed: a group object on `Over.mk Y.f` (it stays local, `letI := Y.L.grpObjOverMk`, so no data
instance is added here); the units B4a, B4c and B4d of §R.5; anything over a base other than `Spec ℂ`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Library.Families.FLTComplexAdapters

/-- B1. The total space of a complex FLT polarised abelian scheme is integral. Source: Mathlib
`GeometricallyIntegral.isIntegral_of_subsingleton`; FLT port of anthropics/fermats-last-theorem at
6e837e75, `AbelianSchemePropertyBundle` (checked against source); Mumford, *Abelian Varieties*, 2nd
ed. (1974), §4, Def. of an abelian variety (citation not checked against the text). -/
theorem isIntegral_left {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) :
    IsIntegral (Over.mk Y.f).left :=
  FLTComplexAdaptersProofs.isIntegral_left_aux Y

/-- B1. The structure morphism of a complex FLT polarised abelian scheme is projective: the
polarisation's presentation is a closed immersion into projective space over `Spec ℂ`.
Source: NYLL port at 21896ca9, `ClosedImmersionBySections`, `ProjPresentation` (checked against
source); Hartshorne, *Algebraic Geometry* (1977), II §4, definition of a projective morphism, p. 103
(a closed immersion into projective space over the base; citation not checked against the text). -/
theorem isProjective_hom {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) :
    IsProjective (Over.mk Y.f).hom :=
  FLTComplexAdaptersProofs.isProjective_hom_aux Y

attribute [instance] isIntegral_left isProjective_hom

/-- B1. The structure morphism of a complex FLT polarised abelian scheme is smooth (the bundle's
field, as in `relativeAbelianSchemeOfBundle`).
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `AbelianSchemePropertyBundle.smooth`
(field; checked against source). -/
instance smooth_hom {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) : Smooth (Over.mk Y.f).hom :=
  Y.bundle.smooth

example {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) : IsIntegral (Over.mk Y.f).left :=
  inferInstance

example {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) : IsProjective (Over.mk Y.f).hom :=
  inferInstance

example {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) : Smooth (Over.mk Y.f).hom :=
  inferInstance

/-- B1'. The polarisation of a complex FLT polarised abelian scheme is ample by sections, with exponent
`1` (`L ⊗ 1 ≅ L` and the presentation of `L` transported along it). Source: Hartshorne, *Algebraic
Geometry* (1977), II §7, Thm. 7.6 (`L` ample iff some power is very ample; citation not checked against
the text); NYLL port at 21896ca9, `Scheme.Modules.tensorPowOneIso` (checked against source). -/
theorem isAmpleBySections_pol {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) :
    IsAmpleBySections Y.pol Y.f :=
  FLTComplexAdaptersProofs.isAmpleBySections_pol_aux Y

example {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) : ∃ k : ℕ, 0 < k ∧
    Scheme.Modules.ClosedImmersionBySections (Y.pol.tensorPow k) Y.f :=
  isAmpleBySections_pol Y

/-- B4b. The cover of the exponential marking is the exponential in linear coordinates that send the
marked lattice into the period lattice. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd
ed. (2004), Lemma 1.1.1 and Prop. 1.1.2 (citation not checked against the text here;
`markedUniformization` records the same citation as checked against source). -/
theorem markedUniformization_cover (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    ∃ c : b5_V (Fin (markedUniformization X).rank → ℤ) (markedUniformization X).filtration
        ≃L[ℂ] (Fin (dim X.left) → ℂ),
      (∀ z, (markedUniformization X).cover z =
        Additive.toMul (complexExponential X (dim X.left) (c z))) ∧
      ∀ l, c (b5_lattice _ (markedUniformization X).filtration l) ∈ abelianPeriodLattice X :=
  FLTComplexAdaptersProofs.markedUniformization_cover_aux X

example (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    ∃ c : b5_V (Fin (markedUniformization X).rank → ℤ) (markedUniformization X).filtration
        ≃L[ℂ] (Fin (dim X.left) → ℂ),
      ∀ z, (markedUniformization X).cover z =
        Additive.toMul (complexExponential X (dim X.left) (c z)) :=
  (markedUniformization_cover X).imp fun _ h ↦ h.1

end HodgeLean.Foundations.Library.Families.FLTComplexAdapters
