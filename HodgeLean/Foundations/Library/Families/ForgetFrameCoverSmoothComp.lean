module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # HM-A2c-smcov (library): smoothness of a scheme over a smooth one through a smooth or étale map

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.150 (ℳ is a smooth quasi-projective variety with a universal abelian
scheme) and lem:locus l.357 ("the smooth projective family f : 𝒜 → ℳ"). Route: smoothness of ℳ plus
étaleness of the forget-frame cover map.

- `smooth_hom_of_overHom`: for a morphism `c : X ⟶ Y` of schemes over `S`, if `Y` is smooth over `S` and `c.left`
  is smooth, then `X` is smooth over `S`.
- `forgetFrameCover_smooth_of_etale`: the binder `[hsm : Smooth (Over.mk (ι ≫ πH)).hom]` of the rows 47/48 supplier
  application `g34HModFamilyFibreIso_forgetFrameCarrier`, from `Smooth πM` and `Etale c.left` for the forget-frame
  map `c : Over.mk (ι ≫ πH) ⟶ Over.mk πM`.

Scope: both follow from Mathlib's `AlgebraicGeometry.smooth_comp` and the instance `Etale f → Smooth f`; nothing
about FLT's moduli is used here. The two geometric inputs at FLT's data are the statements of
`ForgetFrameCoverSmooth.lean`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families

universe u

/-- **Smoothness over the base through a morphism over the base.** If `c : X ⟶ Y` is a morphism of schemes over
`S`, `Y` is smooth over `S` and `c.left` is smooth, then `X` is smooth over `S`. Source: Hartshorne, *Algebraic
Geometry* (1977), Prop. III.10.1(c), composition of smooth morphisms (citation not checked against the text);
Mathlib `AlgebraicGeometry.smooth_comp` and `CategoryTheory.Over.w`. -/
theorem smooth_hom_of_overHom {S : Scheme.{u}} {X Y : Over S} (c : X ⟶ Y) [Smooth Y.hom]
    [Smooth c.left] : Smooth X.hom := by
  rw [← Over.w c]
  infer_instance

/-- **The cover is smooth when ℳ is smooth and the forget-frame map is étale.** For morphisms `ι : Hθ ⟶ H`,
`πH : H ⟶ T`, `πM : M ⟶ T` and `c : Over.mk (ι ≫ πH) ⟶ Over.mk πM` with `πM` smooth and `c.left` étale,
`(Over.mk (ι ≫ πH)).hom` is smooth: the form of the binder `hsm` of `g34HModFamilyFibreIso_forgetFrameCarrier`
(at `T = Spec ℂ`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.150 (ℳ smooth;
checked against source); Hartshorne, *Algebraic Geometry* (1977), Prop. III.10.1(c) and Ex. III.10.3 (étale =
smooth of relative dimension 0) (citation not checked against the text); `smooth_hom_of_overHom`. -/
theorem forgetFrameCover_smooth_of_etale {T H Hθ M : Scheme.{u}} (ι : Hθ ⟶ H) (πH : H ⟶ T)
    (πM : M ⟶ T) (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM) [Smooth πM] [Etale c.left] :
    Smooth (Over.mk (ι ≫ πH)).hom :=
  haveI : Smooth (Over.mk πM).hom := ‹Smooth πM›
  smooth_hom_of_overHom c

end HodgeLean.Foundations.Library.Families
