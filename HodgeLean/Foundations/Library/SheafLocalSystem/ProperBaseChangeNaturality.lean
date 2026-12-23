/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: Stacks, https://github.com/AxiomMath/Stacks
Commit: c496df0d9beea9deaeabcea8492605f9a0a2313b
File: StacksFrontier/AlgebraicGeometry/Properties/ExtendFiniteType/LerayDegreewise.lean
  The upstream file, and the LICENSE file of the project, have no copyright line.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.ProperBaseChangeAbelian
public import HodgeLean.Foundations.Library.HigherDirectImage.Composite

@[expose] public section

/-!
# Naturality of F1's proper base change at a point in the sheaf (unit G3b-A, first half of G3b-1)

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the stalk `(R¹a_*K)_b` is `H¹(C_b; K)`, with `G` acting through the
deck maps; proper base change is taken as standard there).

For a proper separated map `f : X ⟶ Y`, a point `y : Y` and an abelian sheaf `F` on `X`, F1's port gives the stalk
isomorphism `higherDirectImageStalkIsoSheafH hf hsep y q F : (R^q f_* F)_y ≅ H^q(f⁻¹(y), F|_{f⁻¹(y)})`
([Stacks, Tag 09V5]). The port builds it object by object and states no naturality. This file proves that it is
natural in `F` (`higherDirectImageStalkIsoSheafH_hom_naturality`): along a morphism `u : F ⟶ F'` of abelian sheaves on
`X`, the stalk at `y` of `R^q f_*(u)` corresponds to the map on fibre cohomology induced by the restriction of `u` to
`f⁻¹(y)`. Two of the four isomorphisms the port composes are components of natural isomorphisms; the other two are
pointwise, and this file establishes their naturality:

* `rightDerivedCompObjIso_hom_naturality`: the degreewise comparison `R^n(G ∘ F)(M) ≅ R^nG(F M)` of the ported
  `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso` is natural in `F`-acyclic objects `M` (through
  `rightDerivedFunctorPlusSingleObjIso_inv_naturality`: the inverse of the unit of `RF` at `M[0]` is natural);
* `sheafHIsoRightDerivedSections_hom_naturality`: the port's identification of `Sheaf.H` with right derived global
  sections is natural in the sheaf.

The same degreewise naturality gives the naturality in the sheaf of C6's comparison for a composite
(`higherDirectImage_comp_iso_of_acyclic_hom_naturality`), which unit C6 does not claim.

Used for the deck equivariance `actualStalkSingular_deck`, where the deck action of `g` on `R¹a_*ℚ` is `R¹a_*` of the
constant-sheaf map `constantPushforwardMap` followed by the comparison for a composite. The first factor is this
naturality at `u = constantPushforwardMap (deck g)⁻¹ ℚ`; the second factor (the comparison of C6 along a homeomorphism
over `Y`, read on stalks) is the second half of G3b-1 and is not stated here. The C18 half of the unit (G3b-3) is on
the base as `SheafSingular.sheafH_constant_equiv_singular_naturality`. Scope: general sheaf theory on topological
spaces, abelian-group coefficients; no G34 term.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeNaturality

/-! ### Composites of natural squares -/

section Squares

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]

/-- Two commuting squares, pasted along a common edge, give a commuting square for the composite isomorphisms.
Source: Mathlib `CategoryTheory.Iso.trans_hom`, `CategoryTheory.Category.assoc`. -/
theorem trans_hom_naturality {X X' Y Y' Z Z' : 𝒞} {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    {e : X ≅ Y} {e' : X' ≅ Y'} {k : Y ≅ Z} {k' : Y' ≅ Z'} (h₁ : a ≫ e'.hom = e.hom ≫ b)
    (h₂ : b ≫ k'.hom = k.hom ≫ c) : a ≫ (e' ≪≫ k').hom = (e ≪≫ k).hom ≫ c := by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- A commuting square of isomorphisms commutes for the inverse isomorphisms.
Source: Mathlib `CategoryTheory.Iso.eq_inv_comp`, `CategoryTheory.Iso.symm_hom`. -/
theorem symm_hom_naturality {X X' Y Y' : 𝒞} {a : X ⟶ X'} {b : Y ⟶ Y'} {e : Y ≅ X} {e' : Y' ≅ X'}
    (h : b ≫ e'.hom = e.hom ≫ a) : a ≫ e'.symm.hom = e.symm.hom ≫ b := by
  rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- A functor carries a commuting square of isomorphisms to one.
Source: Mathlib `CategoryTheory.Functor.mapIso_hom`, `CategoryTheory.Functor.map_comp`. -/
theorem mapIso_hom_naturality (Φ : 𝒞 ⥤ 𝒟) {X X' Y Y' : 𝒞} {a : X ⟶ X'} {b : Y ⟶ Y'} {e : X ≅ Y}
    {e' : X' ≅ Y'} (h : a ≫ e'.hom = e.hom ≫ b) :
    Φ.map a ≫ (Φ.mapIso e').hom = (Φ.mapIso e).hom ≫ Φ.map b := by
  rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Φ.map_comp, h, Φ.map_comp]

end Squares

/-! ### The degreewise comparison of a composite is natural -/

section Comparison

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D]

/-- The ported identification `F(X[n]) ≅ F(X)[n]` in the bounded below homotopy category is natural in `X`.
Source: Mathlib `HomologicalComplex.singleMapHomologicalComplex` (a natural isomorphism), read through the fully
faithful inclusion `HomotopyCategory.Plus.ι`; ported
`Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso`. -/
theorem mapHomotopyCategoryPlusSingleObjIso_hom_naturality (F : C ⥤ D) [F.Additive] (n : ℤ)
    {X X' : C} (u : X ⟶ X') :
    F.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.singleFunctor C n).map u) ≫
        (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F n X').hom =
      (Stacks.Cohomology.LerayDegreewise.mapHomotopyCategoryPlusSingleObjIso F n X).hom ≫
        (HomotopyCategory.Plus.singleFunctor D n).map (F.map u) := by
  apply (HomotopyCategory.Plus.ι D).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  change (HomotopyCategory.Plus.ι D).map
        (F.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.singleFunctor C n).map u)) ≫
        (HomotopyCategory.Plus.ι D).map ((HomotopyCategory.Plus.ι D).preimage
          (X := F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C n).obj X'))
          (Y := (HomotopyCategory.Plus.singleFunctor D n).obj (F.obj X'))
          ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
            ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app X'))) =
      (HomotopyCategory.Plus.ι D).map ((HomotopyCategory.Plus.ι D).preimage
          (X := F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C n).obj X))
          (Y := (HomotopyCategory.Plus.singleFunctor D n).obj (F.obj X))
          ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
            ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app X))) ≫
        (HomotopyCategory.Plus.ι D).map ((HomotopyCategory.Plus.singleFunctor D n).map (F.map u))
  erw [Functor.map_preimage, Functor.map_preimage]
  change (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((HomologicalComplex.single C (ComplexShape.up ℤ) n).map u)) ≫
        (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app X') =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app X) ≫
        (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((HomologicalComplex.single D (ComplexShape.up ℤ) n).map (F.map u))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.naturality u)

/-- For `F`-acyclic objects, the ported identification `RF(M[0]) ≅ F(M)[0]` (the inverse of a component of the unit
of `RF`, then `F(M[0]) ≅ F(M)[0]`) is natural in `M`.
Source: Mathlib `Functor.rightDerivedFunctorPlusUnith` (a natural transformation) and
`Functor.singleFunctorPlusIsoCompQh` (ported, a natural isomorphism); ported
`Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso`. -/
theorem rightDerivedFunctorPlusSingleObjIso_hom_naturality (F : C ⥤ D) [F.Additive] {M M' : C}
    (u : M ⟶ M') (hM : F.rightAcyclic M) (hM' : F.rightAcyclic M') :
    F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map u) ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M' hM').hom =
      (Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso F M hM).hom ≫
        (DerivedCategory.Plus.singleFunctor D 0).map (F.map u) := by
  unfold Stacks.Cohomology.LerayDegreewise.rightDerivedFunctorPlusSingleObjIso
  exact trans_hom_naturality
    (mapIso_hom_naturality F.rightDerivedFunctorPlus
      ((Functor.singleFunctorPlusIsoCompQh (A := C) 0).hom.naturality u))
    (trans_hom_naturality
      (symm_hom_naturality
        (F.rightDerivedFunctorPlusUnith.naturality ((HomotopyCategory.Plus.singleFunctor C 0).map u)))
      (trans_hom_naturality
        (mapIso_hom_naturality DerivedCategory.Plus.Qh (mapHomotopyCategoryPlusSingleObjIso_hom_naturality F 0 u))
        (symm_hom_naturality ((Functor.singleFunctorPlusIsoCompQh (A := D) 0).hom.naturality (F.map u)))))

/-- **The degreewise comparison `R^n(G ∘ F)(M) ≅ R^nG(F M)` is natural** in the `F`-acyclic object `M`. Source: The
Stacks Project (2026 online edition), Tag 015M (the comparison of a composite of derived functors; citation not
checked against the text); ported `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`, whose factors are
components of the natural isomorphisms `Stacks.DerivedIndexing.rightDerivedIso` and
`Stacks.Cohomology.DerivedPushforwardSections.compIso`, and of `rightDerivedFunctorPlusSingleObjIso`. -/
theorem rightDerivedCompObjIso_hom_naturality (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) {M M' : C} (u : M ⟶ M')
    (hM : F.rightAcyclic M) (hM' : F.rightAcyclic M') (n : ℕ) :
    ((F ⋙ G).rightDerived n).map u ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M' hM' n).hom =
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n).hom ≫
        (G.rightDerived n).map (F.map u) := by
  unfold Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso
  exact trans_hom_naturality ((Stacks.DerivedIndexing.rightDerivedIso (F ⋙ G) n).hom.naturality u)
    (trans_hom_naturality
      (mapIso_hom_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ))
        ((Stacks.Cohomology.DerivedPushforwardSections.compIso F G hFG).hom.naturality
          ((DerivedCategory.Plus.singleFunctor C 0).map u)))
      (trans_hom_naturality
        (mapIso_hom_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ))
          (mapIso_hom_naturality G.rightDerivedFunctorPlus
            (rightDerivedFunctorPlusSingleObjIso_hom_naturality F u hM hM')))
        (symm_hom_naturality ((Stacks.DerivedIndexing.rightDerivedIso G n).hom.naturality (F.map u)))))

end Comparison

/-! ### C6's comparison for a composite is natural -/

section Composite

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- **C6's comparison `R^q(g ∘ f)_* F ≅ R^q g_*(f_* F)` is natural** in the abelian sheaf `F` (among sheaves without
higher direct images under `f`). Unit C6 records that it does not claim this; it is the naturality read through
`actualCompactR1Iso`. Source: The Stacks Project (2026 online edition), Tag 015M (the comparison of a composite of
derived functors; citation not checked against the text); C6 `HigherDirectImage.higherDirectImage_comp_iso_of_acyclic`;
`rightDerivedCompObjIso_hom_naturality`. -/
theorem higherDirectImage_comp_iso_of_acyclic_hom_naturality {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {F F' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (u : F ⟶ F')
    (hF : ∀ q : ℕ, 0 < q → IsZero (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj F))
    (hF' : ∀ q : ℕ, 0 < q → IsZero (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj F'))
    (q : ℕ) :
    ((Stacks.Topology.pushforwardSheafFunctor (f ≫ g)).rightDerived q).map u ≫
        (HodgeLean.Foundations.Library.HigherDirectImage.higherDirectImage_comp_iso_of_acyclic f g F' hF' q).hom =
      (HodgeLean.Foundations.Library.HigherDirectImage.higherDirectImage_comp_iso_of_acyclic f g F hF q).hom ≫
        ((Stacks.Topology.pushforwardSheafFunctor g).rightDerived q).map
          ((Stacks.Topology.pushforwardSheafFunctor f).map u) := by
  unfold HodgeLean.Foundations.Library.HigherDirectImage.higherDirectImage_comp_iso_of_acyclic
  exact trans_hom_naturality
    ((Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso
      (HodgeLean.Foundations.Library.HigherDirectImage.pushforwardSheafFunctorCompIso f g) q).hom.naturality u)
    (rightDerivedCompObjIso_hom_naturality _ _ _ u _ _ q)

end Composite

/-! ### Sheaf cohomology as right derived global sections, naturally -/

section SheafH

universe u

/-- The port's identification `Sheaf.H G n ≅ R^nΓ(Z, G)` (`ProperBaseChange.sheafHIsoRightDerivedSections`) is natural
in `G`: each of its three factors is the component at `G` of a natural isomorphism.
Source: ported `Stacks.Cohomology.TerminalCohomology.functorHIso` (with `functorHIso_app`),
`Stacks.Cohomology.FreeYonedaUnivLE.cohomologyPresheafObjIsoPinned` and
`cohomologyPresheafObjIsoRightDerivedSectionsOfEnoughInjectives`. -/
theorem sheafHIsoRightDerivedSections_hom_naturality (Z : TopCat.{u})
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u})]
    {G G' : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}} (g : G ⟶ G') (n : ℕ) :
    (Sheaf.functorH (Opens.grothendieckTopology Z) n).map g ≫
        (ProperBaseChange.sheafHIsoRightDerivedSections Z G' n).hom =
      (ProperBaseChange.sheafHIsoRightDerivedSections Z G n).hom ≫
        ((Stacks.Topology.sectionsFunctor Z).rightDerived n).map g := by
  unfold ProperBaseChange.sheafHIsoRightDerivedSections
    Stacks.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections
    Stacks.Cohomology.FreeYonedaUnivLE.cohomologyPresheafObjIsoPinned
    Stacks.Cohomology.FreeYonedaUnivLE.cohomologyPresheafObjIsoRightDerivedSectionsOfEnoughInjectives
  have h₁ := (Stacks.Cohomology.TerminalCohomology.functorHIso (Opens.grothendieckTopology Z) ⊤
    Stacks.Cohomology.TerminalCohomology.topIsTerminal n).hom.naturality g
  have h₂ := ((Abelian.extFunctor n).mapIso
    ((Stacks.Cohomology.FreeYonedaUnivLE.freeYonedaIso.{u} (Opens.grothendieckTopology Z)).app
      ⊤).symm.op).hom.naturality g
  have h₃ := (Stacks.Cohomology.FreeYonedaUnivLE.nonempty_extFunctorObj_iso_rightDerived_sections_of_enoughInjectives.{u}
    (Opens.grothendieckTopology Z) ⊤ n).some.hom.naturality g
  exact trans_hom_naturality (symm_hom_naturality h₁) (trans_hom_naturality (symm_hom_naturality h₂) h₃)

end SheafH

/-! ### Proper base change at a point is natural in the sheaf -/

section ProperBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- **Proper base change at a point is natural in the sheaf.** For a proper separated map `f : X ⟶ Y`, a point
`y : Y` and a morphism `u : F ⟶ F'` of abelian sheaves on `X`, F1's stalk isomorphism
`(R^q f_* F)_y ≅ H^q(f⁻¹(y), F|_{f⁻¹(y)})` carries the stalk at `y` of `R^q f_*(u)` to the map on the cohomology of
the fibre induced by the restriction of `u` to `f⁻¹(y)`.
Source: The Stacks Project (2026 online edition), Tag 09V5 (proper base change; checked against source in F1's
port); B. Iversen, *Cohomology of Sheaves*, Universitext (1986), §VII.1 (the base change map is natural in the
sheaf; citation not checked against the text); F1 `ProperBaseChange.higherDirectImageStalkIsoSheafH`. -/
theorem higherDirectImageStalkIsoSheafH_hom_naturality {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y)) (y : Y)
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y)))
      AddCommGrpCat.{u})]
    (q : ℕ) {F F' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (u : F ⟶ F') :
    ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q ⋙
        Stacks.Topology.sheafStalkFunctor y).map u ≫
        (ProperBaseChange.higherDirectImageStalkIsoSheafH hf hsep y q F').hom =
      (ProperBaseChange.higherDirectImageStalkIsoSheafH hf hsep y q F).hom ≫
        (Sheaf.functorH (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) q).map
          ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).map u) := by
  unfold ProperBaseChange.higherDirectImageStalkIsoSheafH ProperBaseChange.higherDirectImageStalkIso
  exact trans_hom_naturality
    (trans_hom_naturality
      ((Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso
        (F := Stacks.Topology.pushforwardSheafFunctor f) (Stacks.Topology.sheafStalkFunctor y) q).hom.naturality u)
      (trans_hom_naturality
        ((Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso
          (ProperBaseChange.stalkIsoFiberSections y hf.isClosedMap
            (hf.isCompact_preimage isCompact_singleton) hsep) q).hom.naturality u)
        (rightDerivedCompObjIso_hom_naturality _ _ _ u _ _ q)))
    (symm_hom_naturality (sheafHIsoRightDerivedSections_hom_naturality _
      ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).map u) q))

/-- Elementwise form of `higherDirectImageStalkIsoSheafH_hom_naturality`.
Source: `higherDirectImageStalkIsoSheafH_hom_naturality`; Mathlib `ConcreteCategory.congr_hom`. -/
theorem higherDirectImageStalkIsoSheafH_hom_naturality_apply {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y)) (y : Y)
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y)))
      AddCommGrpCat.{u})]
    (q : ℕ) {F F' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (u : F ⟶ F')
    (x : ToType (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q ⋙
        Stacks.Topology.sheafStalkFunctor y).obj F)) :
    (ProperBaseChange.higherDirectImageStalkIsoSheafH hf hsep y q F').hom
        (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q ⋙
          Stacks.Topology.sheafStalkFunctor y).map u x) =
      Sheaf.H.map ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).map u) q
        ((ProperBaseChange.higherDirectImageStalkIsoSheafH hf hsep y q F).hom x) :=
  ConcreteCategory.congr_hom (higherDirectImageStalkIsoSheafH_hom_naturality hf hsep y q u) x

end ProperBaseChange

end HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeNaturality
