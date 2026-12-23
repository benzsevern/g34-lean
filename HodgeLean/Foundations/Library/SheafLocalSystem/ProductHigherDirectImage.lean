module

public import HodgeLean.Foundations.Library.SheafLocalSystem.HigherDirectImageOpen
public import HodgeLean.Foundations.Library.SheafLocalSystem.HomeomorphCohomology
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.UnitInterval
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.SpectralSpaceLimit.PullbackAsAMorphismOfDeltaFunctors

@[expose] public section

/-!
# Higher direct images along a product projection (chain C item (d), reduced to one input)

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.473, citing DW1 §2 (the parabolic cohomology of a locally trivial
family is a local system).
Iversen, *Cohomology of Sheaves*, Universitext (1986), §VII.1 (proper base change for the projection
`V × Z → V` with `Z` compact Hausdorff; citation not checked against the text).

For spaces `V`, `Z` write `prV : V × Z → V`, `prZ : V × Z → Z` for the projections, `c(V)` for the constant sheaf
functor on `V` and `Γ(Z)` for global sections on `Z`.

* `constantSheaf_preservesFiniteLimits`, `constantSheaf_preservesFiniteColimits`,
  `constantSheaf_preservesHomology`: `c(T)` is exact on abelian sheaves over any space `T` (it is the constant
  presheaf functor, a right adjoint of `colim`, followed by sheafification, and it is a left adjoint);
* `germ_constantSheaf_top_bijective`: over a connected, locally connected `V` the germ maps of `c(V).obj A` on
  all of `V` are bijective;
* `productHigherDirectImageIso`: given (d1) an isomorphism `prZ⁻¹ ⋙ prV_* ≅ Γ(Z) ⋙ c(V)` and (d2) acyclicity of
  `prZ⁻¹ I` for `prV_*` at every injective `I`, `R^q prV_*(prZ⁻¹ G) ≅ c(V).obj (R^q Γ(Z) G)`;
* `higherDirectImage_fst_germ_bijective_of_steps`: under (d1) and (d2), the germ maps over a connected, locally
  connected `V` of `R^q prV_*(prZ⁻¹ G)` are bijective (the statement of item (d));
* `rightAcyclic_sheafPullback_prZ`: input (d2) holds for a compact Hausdorff `Z` (F1's proper base change at the
  points of `V`; the fibre over `v` is `Z` by `fiberHomeomorph`, and the restriction of `prZ⁻¹ I` to it is the
  inverse image of `I`, `subsingleton_H_restriction_sheafPullback_prZ`);
* `higherDirectImage_fst_germ_bijective_of_iso`: item (d) for a compact Hausdorff `Z` from input (d1) alone.

Not shown here: input (d1), the isomorphism `prZ⁻¹ ⋙ prV_* ≅ Γ(Z) ⋙ c(V)` (degree-zero proper base change for the
product, natural in the sheaf).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology Stacks.Topology
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open HodgeLean.Foundations.Library.SheafLocalSystem.HigherDirectImageOpen

namespace HodgeLean.Foundations.Library.SheafLocalSystem.ProductHigherDirectImage

section ConstantSheaf

variable (T : TopCat.{0})

/-- The constant sheaf functor preserves finite colimits (it is a left adjoint).
Source: Mathlib `CategoryTheory.constantSheafAdj`, `CategoryTheory.Adjunction.leftAdjoint_preservesColimits`. -/
instance constantSheaf_preservesFiniteColimits :
    PreservesFiniteColimits (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) := by
  haveI : PreservesColimitsOfSize.{0, 0}
      (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) :=
    (constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{0}
      terminalIsTerminal).leftAdjoint_preservesColimits
  exact PreservesColimitsOfSize.preservesFiniteColimits _

/-- The constant sheaf functor preserves finite limits: the constant presheaf functor is a right adjoint (of
`colim`) and sheafification preserves finite limits.
Source: Mathlib `CategoryTheory.Limits.colimConstAdj`, `CategoryTheory.presheafToSheaf` (left exact). -/
instance constantSheaf_preservesFiniteLimits :
    PreservesFiniteLimits (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) := by
  haveI : PreservesLimits (Functor.const (Opens T)ᵒᵖ : AddCommGrpCat.{0} ⥤ _) :=
    colimConstAdj.rightAdjoint_preservesLimits
  show PreservesFiniteLimits (Functor.const (Opens T)ᵒᵖ ⋙
    presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
  infer_instance

/-- The constant sheaf functor is exact.
Source: Mathlib `CategoryTheory.Functor.preservesHomologyOfExact`. -/
instance constantSheaf_preservesHomology :
    (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).PreservesHomology :=
  Functor.preservesHomologyOfExact _

/-- Over a connected, locally connected space the germ maps of a constant sheaf on the whole space are bijective.
Source: ported Stacks `Weil.ConstantSheafSections.constSection_bijective` and
`Weil.ConstantSheafSections.germ_constSection_top_bijective` (The Stacks Project, Tag 01EW). -/
theorem germ_constantSheaf_top_bijective (V : Type) [TopologicalSpace V] [ConnectedSpace V]
    [LocallyConnectedSpace V] (A : AddCommGrpCat.{0}) (y : V) :
    Function.Bijective (TopCat.Presheaf.germ
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0}).obj A).obj ⊤ y
      trivial) := by
  have h1 := Weil.ConstantSheafSections.germ_constSection_top_bijective (X := TopCat.of V) A y
  have hU : IsConnected ((⊤ : Opens (TopCat.of V)) : Set (TopCat.of V)) := by
    rw [Opens.coe_top]
    exact isConnected_univ
  have h2 := Weil.ConstantSheafSections.constSection_bijective (X := TopCat.of V) A hU
  exact (Function.Bijective.of_comp_iff _ h2).1 h1

end ConstantSheaf

section Product

variable (V Z : Type) [TopologicalSpace V] [TopologicalSpace Z]

/-- The projection `V × Z → V`. -/
abbrev prV : TopCat.of (V × Z) ⟶ TopCat.of V := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The projection `V × Z → Z`. -/
abbrev prZ : TopCat.of (V × Z) ⟶ TopCat.of Z := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

/-- `prV_*` is additive (the ported instance, named at `prV`, where instance search does not find it).
Source: ported `Stacks.Topology.pushforwardSheafFunctor_additive`. -/
instance prV_pushforward_additive : (pushforwardSheafFunctor (prV V Z)).Additive :=
  Stacks.Topology.pushforwardSheafFunctor_additive _

/-- `prV_*` preserves finite limits (named at `prV`).
Source: ported `TopologicalSpace.ProperBaseChange.preservesFiniteLimits_pushforwardSheafFunctor`. -/
instance prV_pushforward_preservesFiniteLimits : PreservesFiniteLimits (pushforwardSheafFunctor (prV V Z)) :=
  ProperBaseChange.preservesFiniteLimits_pushforwardSheafFunctor _

/-- `prZ⁻¹` is additive (named at `prZ`).
Source: ported `Stacks.Cohomology.AbelianColimit.sheafPullback_additive`. -/
instance prZ_sheafPullback_additive : (sheafPullback (prZ V Z)).Additive :=
  Stacks.Cohomology.AbelianColimit.sheafPullback_additive _

/-- `prZ⁻¹` preserves finite limits (named at `prZ`).
Source: ported `Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteLimits`. -/
instance prZ_sheafPullback_preservesFiniteLimits : PreservesFiniteLimits (sheafPullback (prZ V Z)) :=
  Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteLimits _

/-- `prZ⁻¹` preserves finite colimits (named at `prZ`).
Source: ported `Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteColimits`. -/
instance prZ_sheafPullback_preservesFiniteColimits : PreservesFiniteColimits (sheafPullback (prZ V Z)) :=
  Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteColimits _

/-- `c(V)` is exact (named at `TopCat.of V`).
Source: `constantSheaf_preservesHomology`. -/
instance constantSheaf_of_preservesHomology :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0}).PreservesHomology :=
  constantSheaf_preservesHomology (TopCat.of V)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- **`R^q prV_*(prZ⁻¹ G)` is the constant sheaf on `H^q(Z, G)`, from two inputs.** Given (d1) an isomorphism
`prZ⁻¹ ⋙ prV_* ≅ Γ(Z) ⋙ c(V)` and (d2) acyclicity for `prV_*` of `prZ⁻¹ I` at every injective `I`, the Grothendieck
comparison for the exact `prZ⁻¹` and the exactness of `c(V)` give `R^q prV_*(prZ⁻¹ G) ≅ c(V).obj (R^q Γ(Z) G)`.
Source: Iversen, *Cohomology of Sheaves*, Universitext (1986), §VII.1 (inputs (d1), (d2) for compact Hausdorff `Z`;
citation not checked against the text); The Stacks Project (2026 online edition), Tag 015M (Grothendieck
comparison, Stacks port `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`). -/
def productHigherDirectImageIso
    (e : sheafPullback (prZ V Z) ⋙ pushforwardSheafFunctor (prV V Z) ≅
      Stacks.Topology.sectionsFunctor (TopCat.of Z) ⋙
        constantSheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0})
    (hacyc : ∀ I : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0}, Injective I →
      (pushforwardSheafFunctor (prV V Z)).rightAcyclic ((sheafPullback (prZ V Z)).obj I))
    (q : ℕ) (G : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0}) :
    (higherDirectImageFunctor (prV V Z) q).obj ((sheafPullback (prZ V Z)).obj G) ≅
      (constantSheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0}).obj
        (((Stacks.Topology.sectionsFunctor (TopCat.of Z)).rightDerived q).obj G) :=
  (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (sheafPullback (prZ V Z))
      (pushforwardSheafFunctor (prV V Z)) hacyc G (Functor.rightAcyclic_of_exact _ G) q).symm ≪≫
    (Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso e q).app G ≪≫
    ((Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso
      (F := Stacks.Topology.sectionsFunctor (TopCat.of Z))
      (constantSheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0}) q).app G).symm

/-- **Item (d) from its two inputs.** Under (d1) and (d2) of `productHigherDirectImageIso`, the germ maps over a
connected, locally connected `V` of `R^q prV_*(prZ⁻¹ G)` are bijective.
Source: `productHigherDirectImageIso`, `germ_constantSheaf_top_bijective`. -/
theorem higherDirectImage_fst_germ_bijective_of_steps [ConnectedSpace V] [LocallyConnectedSpace V]
    (e : sheafPullback (prZ V Z) ⋙ pushforwardSheafFunctor (prV V Z) ≅
      Stacks.Topology.sectionsFunctor (TopCat.of Z) ⋙
        constantSheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0})
    (hacyc : ∀ I : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0}, Injective I →
      (pushforwardSheafFunctor (prV V Z)).rightAcyclic ((sheafPullback (prZ V Z)).obj I))
    (G : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0}) (q : ℕ) (y : V) :
    Function.Bijective (TopCat.Presheaf.germ
      ((higherDirectImageFunctor (prV V Z) q).obj ((sheafPullback (prZ V Z)).obj G)).obj ⊤ y trivial) :=
  germ_bijective_of_iso (productHigherDirectImageIso V Z e hacyc q G).symm ⊤ y trivial
    (germ_constantSheaf_top_bijective V _ y)

/-- The fibre of `prV` over `v` is `Z`, by the second coordinate.
Source: Mathlib `Homeomorph` (definition). -/
def fiberHomeomorph (v : V) : ↥(ProperBaseChange.fiber (prV V Z) v) ≃ₜ Z where
  toFun p := p.1.2
  invFun z := ⟨(v, z), rfl⟩
  left_inv p := Subtype.ext (Prod.ext p.2.symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- `fiberHomeomorph` as an isomorphism of spaces.
Source: Mathlib `TopCat.isoOfHomeo`. -/
def fiberIso (v : V) : TopCat.of ↥(ProperBaseChange.fiber (prV V Z) v) ≅ TopCat.of Z :=
  TopCat.isoOfHomeo (X := TopCat.of ↥(ProperBaseChange.fiber (prV V Z) v)) (Y := TopCat.of Z)
    (fiberHomeomorph V Z v)

/-- `fiberIso` is the inclusion of the fibre followed by `prZ`.
Source: `fiberHomeomorph` (definition). -/
theorem fiberIso_hom (v : V) :
    (fiberIso V Z v).hom =
      Stacks.subsetInclusion (TopCat.of (V × Z)) (ProperBaseChange.fiber (prV V Z) v) ≫ prZ V Z :=
  rfl

/-- The restriction of `prZ⁻¹ I` to a fibre of `prV` has no cohomology in positive degrees when `I` is injective:
it is the inverse image of `I` along the homeomorphism `fiberIso`.
Source: `HomeomorphCohomology.sheafHEquivOfPullbackIso`; ported Weil `TopCat.SheafCohomology.pullbackCompIso`;
Mathlib `CategoryTheory.Abelian.Ext.eq_zero_of_injective`. -/
theorem subsingleton_H_restriction_sheafPullback_prZ
    (I : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0}) [Injective I] (v : V) (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H.{0}
      ((Stacks.Topology.restrictionFunctor (TopCat.of (V × Z)) (ProperBaseChange.fiber (prV V Z) v)).obj
        ((sheafPullback (prZ V Z)).obj I)) (n + 1)) := by
  have α : (sheafPullback (fiberIso V Z v).hom).obj I ≅
      (Stacks.Topology.restrictionFunctor (TopCat.of (V × Z)) (ProperBaseChange.fiber (prV V Z) v)).obj
        ((sheafPullback (prZ V Z)).obj I) :=
    eqToIso (congrArg (fun k ↦ (sheafPullback k).obj I) (fiberIso_hom V Z v)) ≪≫
      (TopCat.SheafCohomology.pullbackCompIso (prZ V Z)
        (Stacks.subsetInclusion (TopCat.of (V × Z)) (ProperBaseChange.fiber (prV V Z) v))).app I
  haveI : Subsingleton (CategoryTheory.Sheaf.H.{0} I (n + 1)) :=
    ⟨fun a b ↦ (Abelian.Ext.eq_zero_of_injective a).trans (Abelian.Ext.eq_zero_of_injective b).symm⟩
  exact (HomeomorphCohomology.sheafHEquivOfPullbackIso (fiberIso V Z v) I _ α (n + 1)).toEquiv.subsingleton

/-- **Input (d2) for a compact Hausdorff `Z`.** For an injective abelian sheaf `I` on `Z`, `prZ⁻¹ I` is acyclic for
`prV_*`: by proper base change its higher direct images have the cohomology of the fibres as stalks, and each fibre
carries a copy of `I`.
Source: The Stacks Project (2026 online edition), Tag 09V5 (F1 `isZero_rightDerived_pushforward_of_isZero_fiber`);
`subsingleton_H_restriction_sheafPullback_prZ`; Mathlib `isProperMap_fst_of_compactSpace`. -/
theorem rightAcyclic_sheafPullback_prZ [CompactSpace Z] [T2Space Z]
    (I : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0}) (hI : Injective I) :
    (pushforwardSheafFunctor (prV V Z)).rightAcyclic ((sheafPullback (prZ V Z)).obj I) := by
  haveI := hI
  have hf : IsProperMap ((prV V Z).hom : V × Z → V) := isProperMap_fst_of_compactSpace
  have hsep : IsSeparatedMap ((prV V Z).hom : V × Z → V) := by
    intro p₁ p₂ he hne
    have hz : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext he h)
    obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := t2_separation hz
    exact ⟨Prod.snd ⁻¹' A, Prod.snd ⁻¹' B, hA.preimage continuous_snd, hB.preimage continuous_snd, hpA, hpB,
      hAB.preimage _⟩
  rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
  intro p hp
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  refine ProperBaseChange.isZero_rightDerived_pushforward_of_isZero_fiber hf.isClosedMap
    (fun y ↦ hf.isCompact_preimage isCompact_singleton) hsep _ _ fun v ↦ ?_
  haveI := subsingleton_H_restriction_sheafPullback_prZ V Z I v n
  exact (AddCommGrpCat.isZero_of_subsingleton _).of_iso
    (ProperBaseChange.sheafHIsoRightDerivedSections _ _ _).symm

/-- **Item (d) from input (d1) alone**, for a compact Hausdorff `Z` (input (d2) is
`rightAcyclic_sheafPullback_prZ`).
Source: `higherDirectImage_fst_germ_bijective_of_steps`, `rightAcyclic_sheafPullback_prZ`. -/
theorem higherDirectImage_fst_germ_bijective_of_iso [ConnectedSpace V] [LocallyConnectedSpace V]
    [CompactSpace Z] [T2Space Z]
    (e : sheafPullback (prZ V Z) ⋙ pushforwardSheafFunctor (prV V Z) ≅
      Stacks.Topology.sectionsFunctor (TopCat.of Z) ⋙
        constantSheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0})
    (G : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0}) (q : ℕ) (y : V) :
    Function.Bijective (TopCat.Presheaf.germ
      ((higherDirectImageFunctor (prV V Z) q).obj ((sheafPullback (prZ V Z)).obj G)).obj ⊤ y trivial) :=
  higherDirectImage_fst_germ_bijective_of_steps V Z e (rightAcyclic_sheafPullback_prZ V Z) G q y

end Product

end HodgeLean.Foundations.Library.SheafLocalSystem.ProductHigherDirectImage
