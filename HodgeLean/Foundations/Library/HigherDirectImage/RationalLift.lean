module
-- shake: keep-all

public import HodgeLean.Foundations.Library.HigherDirectImage.ModuleStructureDefs

/-!
# The `ℚ`-lift of isomorphisms of abelian sheaves (unit C8b of the Leray chain C)

PAPER: weil-qsqrt3-v1.5.tex is silent on reading the abelian-sheaf isomorphism of `lem:gm` (i)
(TeX l. 468) as an isomorphism of sheaves of `ℚ`-vector spaces.
An additive map between `ℚ`-vector spaces is `ℚ`-linear (Mathlib
`AddMonoidHom.toRatLinearMap`), so the forgetful functor from `ℚ`-modules to abelian groups is
fully faithful, and so is its section-by-section application to sheaves (Mathlib
`fullyFaithfulSheafCompose`).

The underlying abelian sheaf of a sheaf of modules is read, as in unit C8, through the
σ-multiplicity functor at the free module of rank one, `Hom_ℚ(ℚ, –)` (`isotypicHomSheaf ℚ ℚ`); it
is the forgetful functor up to evaluation at `1` (`isotypicHomSelfIso`). This file gives:

* `isotypicHomRatFullyFaithful`: `Hom_ℚ(ℚ, –)` is fully faithful on `ℚ`-modules, with the explicit
  preimage `m ↦ a(m · –)(1)` (no choice);
* `ratSheafIsoOfIsotypicHomIso`: an isomorphism `Hom_ℚ(ℚ, F) ≅ Hom_ℚ(ℚ, G)` of abelian sheaves
  between sheaves `F`, `G` of `ℚ`-modules lifts to `F ≅ G` in `TopCat.Sheaf (ModuleCat ℚ)`, the
  form `SheafLocalSystem.sheafIsoFlatIso` takes; `isotypicHomSheaf_mapIso_ratSheafIsoOfIsotypicHomIso`
  says the lift lies over the given isomorphism;
* `ratSheafIsoOfForget₂Iso`: the same with the underlying abelian sheaves read through
  `forget₂ (ModuleCat ℚ) AddCommGrpCat`.

Not claimed: anything about local systems or the G34 family (unit C19 composes this with C8).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.HigherDirectImage

/-- The additive map `M → N` read off a morphism `Hom_ℚ(ℚ, M) ⟶ Hom_ℚ(ℚ, N)` of abelian groups:
`m ↦ a(m · –)(1)`.
Source: `selfHomAddEquiv` (evaluation at `1`). -/
def ratPreimageAddHom {M N : ModuleCat.{0} ℚ}
    (a : (isotypicHom ℚ ℚ).obj M ⟶ (isotypicHom ℚ ℚ).obj N) : M →+ N :=
  (selfHomAddEquiv ℚ N).toAddMonoidHom.comp (a.hom.comp (selfHomAddEquiv ℚ M).symm.toAddMonoidHom)

/-- `Hom_ℚ(ℚ, –)` is fully faithful on `ℚ`-modules: a morphism `a` of the abelian groups
`Hom_ℚ(ℚ, M) ⟶ Hom_ℚ(ℚ, N)` comes from the `ℚ`-linear map `m ↦ a(m · –)(1)`, linear because every
additive map between `ℚ`-vector spaces is `ℚ`-linear.
Paper silent; standard source: Mathlib `AddMonoidHom.toRatLinearMap` (additive maps of
`ℚ`-vector spaces are `ℚ`-linear).
Source: Mathlib `AddMonoidHom.toRatLinearMap`, `LinearMap.ext_ring`. -/
def isotypicHomRatFullyFaithful : (isotypicHom ℚ ℚ).FullyFaithful where
  preimage {M N} a := ModuleCat.ofHom (ratPreimageAddHom a).toRatLinearMap
  map_preimage {M N} a := by
    refine AddCommGrpCat.ext fun (k : ModuleCat.of ℚ ℚ ⟶ M) => ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    show (a.hom ((selfHomAddEquiv ℚ M).symm (selfHomAddEquiv ℚ M k))).hom 1 = (a.hom k).hom 1
    rw [AddEquiv.symm_apply_apply]
  preimage_map {M N} f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (m : M) => ?_)
    show f.hom (selfHomAddEquiv ℚ M ((selfHomAddEquiv ℚ M).symm m)) = f.hom m
    rw [AddEquiv.apply_symm_apply]

/-- `Hom_ℚ(ℚ, –)` applied section by section is fully faithful on sheaves of `ℚ`-modules.
Source: `isotypicHomRatFullyFaithful`; Mathlib `fullyFaithfulSheafCompose`. -/
def isotypicHomSheafRatFullyFaithful (X : TopCat.{0}) :
    (isotypicHomSheaf ℚ ℚ X).FullyFaithful :=
  fullyFaithfulSheafCompose _ isotypicHomRatFullyFaithful

/-- **The `ℚ`-lift.** An isomorphism of abelian sheaves `Hom_ℚ(ℚ, F) ≅ Hom_ℚ(ℚ, G)` between the
underlying abelian sheaves of two sheaves `F`, `G` of `ℚ`-vector spaces on `X` lifts to an
isomorphism `F ≅ G` of sheaves of `ℚ`-vector spaces (the input of
`SheafLocalSystem.sheafIsoFlatIso`).
Paper silent (weil-qsqrt3 v1.5, §8.1, Lemma `lem:gm` (i), TeX l. 468 works over `K`
without naming the coefficients of the sheaves); standard source: Mathlib
`AddMonoidHom.toRatLinearMap`, `fullyFaithfulSheafCompose`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm` (i), TeX l. 468 (the
statement read; checked against source); Mathlib `Functor.FullyFaithful.preimageIso`. -/
def ratSheafIsoOfIsotypicHomIso {X : TopCat.{0}} {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) X}
    (φ : (isotypicHomSheaf ℚ ℚ X).obj F ≅ (isotypicHomSheaf ℚ ℚ X).obj G) : F ≅ G :=
  (isotypicHomSheafRatFullyFaithful X).preimageIso φ

/-- The `ℚ`-lift lies over the given isomorphism of abelian sheaves.
Source: Mathlib `Functor.FullyFaithful.map_preimage`. -/
theorem isotypicHomSheaf_mapIso_ratSheafIsoOfIsotypicHomIso {X : TopCat.{0}}
    {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) X}
    (φ : (isotypicHomSheaf ℚ ℚ X).obj F ≅ (isotypicHomSheaf ℚ ℚ X).obj G) :
    (isotypicHomSheaf ℚ ℚ X).mapIso (ratSheafIsoOfIsotypicHomIso φ) = φ :=
  Iso.ext ((isotypicHomSheafRatFullyFaithful X).map_preimage φ.hom)

/-- **The `ℚ`-lift, `forget₂` form.** An isomorphism of the underlying abelian sheaves (through
`forget₂ (ModuleCat ℚ) AddCommGrpCat`) of two sheaves of `ℚ`-vector spaces lifts to an isomorphism
of sheaves of `ℚ`-vector spaces.
Source: Mathlib `AddMonoidHom.toRatLinearMap`, `fullyFaithfulSheafCompose`;
`ratSheafIsoOfIsotypicHomIso`, `isotypicHomSheafSelfIso`. -/
def ratSheafIsoOfForget₂Iso {X : TopCat.{0}} {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) X}
    (φ : (sheafCompose (Opens.grothendieckTopology X)
        (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj F ≅
      (sheafCompose (Opens.grothendieckTopology X)
        (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj G) : F ≅ G :=
  ratSheafIsoOfIsotypicHomIso
    (isotypicHomSheafSelfIso ℚ X F ≪≫ φ ≪≫ (isotypicHomSheafSelfIso ℚ X G).symm)

end HodgeLean.Foundations.Library.HigherDirectImage
