module
-- shake: keep-all

public import HodgeLean.Adapters.ExpHolomorphic
public import HodgeLean.Foundations.Library.Analysis.HolomorphicSubmersion

import all Mathlib.Geometry.Manifold.Submersion

/-! # H-mod U1 (S_ℂ) from surjectivity of the differential

Step (S_ℂ) `complexPoint_map_isSubmersion_holomorphic` of the H-mod U1 split says that the map of
complex points of a smooth morphism `f : X ⟶ Y` of complex schemes smooth of relative dimensions `m`
and `n` is a holomorphic submersion with complement `Fin (m - n) → ℂ` on the upstream charts.
`complexPoint_map_isSubmersion_holomorphic_of_mfderiv_surjective` assembles it from:
- holomorphy of `Point.map f` (`HodgeLean.Adapters.spec_contMDiff_pointMap`, from upstream's
  `analyticAt_localChart_symm_map`);
- the holomorphic submersion theorem
  (`HolomorphicSubmersion.isSubmersionAtOfComplement_fin_of_surjective_mfderiv`);
- surjectivity of the differential of `Point.map f` at every complex point (step (S_ℂ.d)), taken as
  a hypothesis.
Mathlib's `Submersion.lean` does not expose `IsSubmersionOfComplement`, so this file reads it
through `import all` to pass from the pointwise statement to the global one. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped ContDiff Manifold
open HodgeLean.Foundations.Library.Analysis.HolomorphicSubmersion

namespace HodgeLean.Foundations.Library.Families.ComplexPointSubmersion

/-- **(S_ℂ) from (S_ℂ.d).** For complex schemes `X`, `Y` smooth of relative dimensions `m` and `n`
and a morphism `f : X ⟶ Y`, if the differential of `Point.map f` is surjective at every complex
point of `X`, then `Point.map f` is a holomorphic submersion with complement `Fin (m - n) → ℂ`.
Source: Huybrechts, Complex Geometry: An Introduction (2005), §1.1 (holomorphic implicit function
theorem; citation not checked against the text);
`HolomorphicSubmersion.isSubmersionAtOfComplement_fin_of_surjective_mfderiv`,
`HodgeLean.Adapters.spec_contMDiff_pointMap`. -/
theorem complexPoint_map_isSubmersion_holomorphic_of_mfderiv_surjective
    {X Y : Over (Spec (CommRingCat.of ℂ))} (m n : ℕ) [SmoothOfRelativeDimension m X.hom]
    [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y)
    (hD : ∀ x : ComplexPoint X,
      Function.Surjective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) (Point.map f) x)) :
    Manifold.IsSubmersionOfComplement (Fin (m - n) → ℂ) 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (Point.map f) :=
  fun x ↦ isSubmersionAtOfComplement_fin_of_surjective_mfderiv
    (HodgeLean.Adapters.spec_contMDiff_pointMap X Y m n f).contMDiffAt (hD x)

end HodgeLean.Foundations.Library.Families.ComplexPointSubmersion

#print axioms HodgeLean.Foundations.Library.Families.ComplexPointSubmersion.complexPoint_map_isSubmersion_holomorphic_of_mfderiv_surjective
