module

public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.ProperBaseChangeAbelian
public import Mathlib.Geometry.RingedSpace.Stalks

@[expose] public section

/-!
# Higher direct images restricted to an open of the base (chain C foundation for unit C11)

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.473 (`R¹π̄_*(j_*L′)` is a local system on `B`), citing Dettweiler–Wewers,
arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (local topological triviality of `(X, D)`; "it follows
immediately that `W` is a local system"). Iversen, *Cohomology of Sheaves*, Universitext (1986), §II.5 (restriction
to an open is exact and the higher direct images are local on the base; citation not checked against the text) and
III.6 (proper base change; citation not checked against the text).

Let `f : X → S` and `f' : X' → S'` be continuous, with open embeddings `ι : S' → S` and `ι' : X' → X` such that
`ι' ≫ f = f' ≫ ι` and `ι'(X') = f⁻¹(ι(S'))` (a cartesian square of open embeddings), and with `f'` proper and
separated. Then for every abelian sheaf `F` on `X` and every `q`

`ι⁻¹ (R^q f_* F) ≅ R^q f'_* (ι'⁻¹ F)`  (`higherDirectImageOpenIso`).

Here `ι⁻¹` is the restriction along an open embedding, `IsOpenEmbedding.sheafPullback` (`openRestriction`), whose
sections over `W` are those over `ι(W)`. Taking `X' = f⁻¹(V)` gives the restriction of `R^q f_*` to an open `V`
(chain C item (a)); taking for `ι'` a homeomorphism `V × Z ≅ π⁻¹(V)` followed by the inclusion gives its
transport along a trivialization over `V` (chain C item (b′)) in the same statement.

Proof: `ι⁻¹ ∘ f_* ≅ ι'⁻¹ ∘ f'_*` on the nose (`pushforwardRestrictIso`, the two opens of `X` agree); `ι⁻¹` is exact,
so it commutes with right derived functors (`rightDerivedPostcomposeIso`); `ι'⁻¹` is exact and carries injective
sheaves, which are flasque, to flasque sheaves, which are `f'_*`-acyclic for a proper separated `f'` by proper base
change at a point (`rightAcyclic_pushforward_openRestriction_of_injective`), so the Grothendieck comparison
`rightDerivedCompObjIso` applies.

Germ transport: a germ map of a sheaf is bijective iff the corresponding germ map of an isomorphic sheaf is
(`germ_bijective_of_iso`), and a germ map of `ι⁻¹ H` over `W` is bijective iff the germ map of `H` over `ι(W)` is
(`germ_bijective_of_openRestriction`, through Mathlib's `PresheafedSpace.restrictStalkIso`).

General sheaf theory, no family or paper object.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology Stacks.Topology

namespace HodgeLean.Foundations.Library.SheafLocalSystem.HigherDirectImageOpen

/-- Restriction of abelian sheaves along an open embedding `ι : T' → T`: the sections over an open `W ⊆ T'` are the
sections over `ι(W)`.
Source: Mathlib `Topology.IsOpenEmbedding.sheafPullback`; The Stacks Project (2026 online edition), Tag 00A1. -/
abbrev openRestriction {T' T : TopCat.{0}} {ι : T' ⟶ T} (hι : IsOpenEmbedding ι) :
    Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0} ⥤
      Sheaf (Opens.grothendieckTopology T') AddCommGrpCat.{0} :=
  hι.sheafPullback AddCommGrpCat.{0}

/-- The higher direct image functor `R^q f_*` of abelian sheaves along `f`.
Source: F1 `Stacks.Topology.pushforwardSheafFunctor`; Mathlib `CategoryTheory.Functor.rightDerived`. -/
abbrev higherDirectImageFunctor {X S : TopCat.{0}} (f : X ⟶ S) (q : ℕ) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⥤
      Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0} :=
  (pushforwardSheafFunctor f).rightDerived q

section Exact

variable {T' T : TopCat.{0}} {ι : T' ⟶ T} (hι : IsOpenEmbedding ι)

/-- Restriction along an open embedding is the inverse image.
Source: Mathlib `Topology.IsOpenEmbedding.sheafPullbackIso`. -/
def pullbackIsoOpenRestriction :
    TopCat.Sheaf.pullback AddCommGrpCat.{0} ι ≅ openRestriction hι :=
  hι.sheafPullbackIso AddCommGrpCat.{0}

/-- The inverse image of abelian sheaves preserves finite colimits (a left adjoint).
Source: Mathlib `TopCat.Sheaf.pullbackPushforwardAdjunction`. -/
instance pullback_preservesFiniteColimits :
    PreservesFiniteColimits (TopCat.Sheaf.pullback AddCommGrpCat.{0} ι) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
    ι).leftAdjoint_preservesColimits.preservesFiniteColimits.{0, 0}

/-- Restriction along an open embedding is additive.
Source: Stacks port `Stacks.Cohomology.BaseChange.abelianInverseImage_additive`. -/
instance openRestriction_additive : (openRestriction hι).Additive :=
  Functor.additive_of_iso (pullbackIsoOpenRestriction hι)

/-- Restriction along an open embedding preserves finite limits.
Source: Stacks port `Stacks.Cohomology.BaseChange.abelianInverseImage_preservesFiniteLimits`. -/
instance openRestriction_preservesFiniteLimits : PreservesFiniteLimits (openRestriction hι) :=
  preservesFiniteLimits_of_natIso (pullbackIsoOpenRestriction hι)

/-- Restriction along an open embedding preserves finite colimits.
Source: Mathlib `TopCat.Sheaf.pullbackPushforwardAdjunction`. -/
instance openRestriction_preservesFiniteColimits : PreservesFiniteColimits (openRestriction hι) :=
  preservesFiniteColimits_of_natIso (pullbackIsoOpenRestriction hι)

/-- Restriction along an open embedding is exact.
Source: Mathlib `Functor.preservesHomologyOfExact`. -/
instance openRestriction_preservesHomology : (openRestriction hι).PreservesHomology :=
  Functor.preservesHomologyOfExact (openRestriction hι)

end Exact

section Square

variable {X S X' S' : TopCat.{0}} (f : X ⟶ S) (f' : X' ⟶ S') {ι : S' ⟶ S} {ι' : X' ⟶ X}
  (hι : IsOpenEmbedding ι) (hι' : IsOpenEmbedding ι')

/-- In a cartesian square of open embeddings, the preimage under `f` of the image of an open `W ⊆ S'` is the image
under `ι'` of its preimage under `f'`.
Source: Mathlib `Topology.IsOpenEmbedding.injective`. -/
theorem preimage_image_eq (w : ι' ≫ f = f' ≫ ι) (hrange : Set.range ι' = f ⁻¹' Set.range ι)
    (W : Opens S') :
    (Opens.map f).obj (hι.functor.obj W) = hι'.functor.obj ((Opens.map f').obj W) := by
  have hw : ∀ x' : X', f (ι' x') = ι (f' x') := fun x' ↦ ConcreteCategory.congr_hom w x'
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hx : x ∈ Set.range ι' := hrange ▸ ⟨y, hyx⟩
    obtain ⟨x', rfl⟩ := hx
    refine ⟨x', ?_, rfl⟩
    have h1 : f' x' = y := hι.injective ((hw x').symm.trans hyx.symm)
    show f' x' ∈ W
    rw [h1]
    exact hy
  · rintro ⟨x', hx', rfl⟩
    exact ⟨f' x', hx', (hw x').symm⟩

/-- Two composites of restriction maps of a presheaf on a space with the same source and target agree (the opens
form a preorder).
Source: Mathlib `CategoryTheory.Functor.map_comp`. -/
theorem presheaf_map_comp_eq {T : TopCat.{0}} (P : TopCat.Presheaf AddCommGrpCat.{0} T)
    {A B C D : (Opens T)ᵒᵖ} (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ C) (d : C ⟶ D) :
    P.map a ≫ P.map b = P.map c ≫ P.map d := by
  rw [← P.map_comp, ← P.map_comp]
  rfl

/-- The presheaf comparison behind `pushforwardRestrictIso`.
Source: `preimage_image_eq`. -/
def pushforwardRestrictPresheafIso (w : ι' ≫ f = f' ≫ ι) (hrange : Set.range ι' = f ⁻¹' Set.range ι)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    ((openRestriction hι).obj ((pushforwardSheafFunctor f).obj F)).obj ≅
      ((pushforwardSheafFunctor f').obj ((openRestriction hι').obj F)).obj :=
  NatIso.ofComponents
    (fun W ↦ F.obj.mapIso (eqToIso (congrArg op (preimage_image_eq f f' hι hι' w hrange W.unop))))
    (fun {W₁ W₂} g ↦ presheaf_map_comp_eq F.obj _ _ _ _)

/-- `ι⁻¹ ∘ f_* ≅ ι'⁻¹ ∘ f'_*` for a cartesian square of open embeddings.
Source: `preimage_image_eq`; Mathlib `fullyFaithfulSheafToPresheaf`. -/
def pushforwardRestrictIso (w : ι' ≫ f = f' ≫ ι) (hrange : Set.range ι' = f ⁻¹' Set.range ι) :
    pushforwardSheafFunctor f ⋙ openRestriction hι ≅
      openRestriction hι' ⋙ pushforwardSheafFunctor f' :=
  NatIso.ofComponents
    (fun F ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (pushforwardRestrictPresheafIso f f' hι hι' w hrange F))
    (fun {F G} α ↦ by
      apply (fullyFaithfulSheafToPresheaf _ _).map_injective
      refine NatTrans.ext (funext fun W ↦ ?_)
      exact (α.hom.naturality _).symm)

section Derived

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- The restriction to an open of an injective abelian sheaf is acyclic for the direct image along a proper
separated map: it is flasque, and flasque sheaves restricted to the compact fibres are acyclic.
Source: The Stacks Project (2026 online edition), Tag 09V5 (F1 `isZero_rightDerived_pushforward_of_isZero_fiber`)
and Tag 09SZ (Stacks port `rightAcyclic_sections_pullback_of_isFlasque`). -/
theorem rightAcyclic_pushforward_openRestriction_of_injective (hf' : IsProperMap (f'.hom : X' → S'))
    (hsep' : IsSeparatedMap (f'.hom : X' → S'))
    (I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) [Injective I] :
    (pushforwardSheafFunctor f').rightAcyclic ((openRestriction hι').obj I) := by
  have hI : TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (X := X) I := isFlasque_of_injective I
  have hJ : TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (X := X')
      ((openRestriction hι').obj I) :=
    ⟨fun {_ _} i ↦ hI.epi (hι'.functor.map i.unop).op⟩
  rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
  intro p hp
  refine ProperBaseChange.isZero_rightDerived_pushforward_of_isZero_fiber hf'.isClosedMap
    (fun y ↦ hf'.isCompact_preimage isCompact_singleton) hsep' _ p fun y ↦ ?_
  have h := rightAcyclic_sections_pullback_of_isFlasque ((openRestriction hι').obj I)
    (hf'.isCompact_preimage (isCompact_singleton (x := y)))
    (fiberPairwiseSeparated_of_isSeparatedMap f' y hsep')
  rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived] at h
  exact h p hp

/-- **Higher direct images restrict to opens of the base.** For a cartesian square of open embeddings
`ι' ≫ f = f' ≫ ι`, `ι'(X') = f⁻¹(ι(S'))`, with `f'` proper and separated, `ι⁻¹ (R^q f_* F) ≅ R^q f'_* (ι'⁻¹ F)`.
Source: Iversen, *Cohomology of Sheaves*, Universitext (1986), §II.5 (higher direct images are local on the base;
citation not checked against the text); The Stacks Project (2026 online edition), Tag 09V5 (acyclicity through
proper base change at a point). -/
def higherDirectImageOpenIso (w : ι' ≫ f = f' ≫ ι) (hrange : Set.range ι' = f ⁻¹' Set.range ι)
    (hf' : IsProperMap (f'.hom : X' → S')) (hsep' : IsSeparatedMap (f'.hom : X' → S')) (q : ℕ)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    (openRestriction hι).obj (((pushforwardSheafFunctor f).rightDerived q).obj F) ≅
      ((pushforwardSheafFunctor f').rightDerived q).obj ((openRestriction hι').obj F) :=
  (Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso
      (F := pushforwardSheafFunctor f) (openRestriction hι) q).app F ≪≫
    (Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso
      (pushforwardRestrictIso f f' hι hι' w hrange) q).app F ≪≫
    Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (openRestriction hι')
      (pushforwardSheafFunctor f')
      (fun I _ ↦ rightAcyclic_pushforward_openRestriction_of_injective f' hι' hf' hsep' I) F
      (Functor.rightAcyclic_of_exact _ F) q

end Derived

end Square

section Germ

/-- A germ map stays bijective across an isomorphism of abelian sheaves.
Source: Mathlib `TopCat.Presheaf.stalkFunctor_map_germ`. -/
theorem germ_bijective_of_iso {T : TopCat.{0}}
    {H₁ H₂ : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}} (e : H₁ ≅ H₂) (U : Opens T) (y : T)
    (hy : y ∈ U) (h : Function.Bijective (TopCat.Presheaf.germ H₁.obj U y hy)) :
    Function.Bijective (TopCat.Presheaf.germ H₂.obj U y hy) := by
  have hc := TopCat.Presheaf.stalkFunctor_map_germ U y hy e.hom.hom
  have hfun : ⇑(ConcreteCategory.hom (TopCat.Presheaf.germ H₂.obj U y hy)) ∘
      ⇑(ConcreteCategory.hom (e.hom.hom.app (op U))) =
      ⇑(ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map e.hom.hom)) ∘
        ⇑(ConcreteCategory.hom (TopCat.Presheaf.germ H₁.obj U y hy)) := by
    funext a
    exact (ConcreteCategory.congr_hom hc a).symm
  have ha : Function.Bijective (ConcreteCategory.hom (e.hom.hom.app (op U))) :=
    ConcreteCategory.bijective_of_isIso _
  have hb : Function.Bijective
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map e.hom.hom)) :=
    ConcreteCategory.bijective_of_isIso _
  have hcomp := hb.comp h
  rw [← hfun] at hcomp
  exact (Function.Bijective.of_comp_iff _ ha).1 hcomp

/-- A germ map of the restriction `ι⁻¹ H` along an open embedding over `W` is bijective iff the germ map of `H` over
`ι(W)` is (here: the forward direction needed by the consumer).
Source: Mathlib `AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ`. -/
theorem germ_bijective_of_openRestriction {T' T : TopCat.{0}} {ι : T' ⟶ T} (hι : IsOpenEmbedding ι)
    (H : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) (W : Opens T') (y : T') (hy : y ∈ W)
    (h : Function.Bijective (TopCat.Presheaf.germ ((openRestriction hι).obj H).obj W y hy)) :
    Function.Bijective (TopCat.Presheaf.germ H.obj (hι.functor.obj W) (ι y) ⟨y, hy, rfl⟩) := by
  let Y : AlgebraicGeometry.PresheafedSpace AddCommGrpCat.{0} := ⟨T, H.obj⟩
  have hc := AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ Y hι W y hy
  have hfun : ⇑(ConcreteCategory.hom (TopCat.Presheaf.germ H.obj (hι.functor.obj W) (ι y) ⟨y, hy, rfl⟩)) =
      ⇑(ConcreteCategory.hom (AlgebraicGeometry.PresheafedSpace.restrictStalkIso Y hι y).hom) ∘
        ⇑(ConcreteCategory.hom (TopCat.Presheaf.germ ((openRestriction hι).obj H).obj W y hy)) := by
    funext a
    exact (ConcreteCategory.congr_hom hc a).symm
  rw [hfun]
  exact (ConcreteCategory.bijective_of_isIso _).comp h

/-- A germ map over an open `U` is bijective iff it is over an equal open.
Source: Mathlib `TopCat.Presheaf.germ`. -/
theorem germ_bijective_of_eq {T : TopCat.{0}} (H : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    {U U' : Opens T} (hU : U = U') (y : T) (hy : y ∈ U)
    (h : Function.Bijective (TopCat.Presheaf.germ H.obj U y hy)) :
    Function.Bijective (TopCat.Presheaf.germ H.obj U' y (hU ▸ hy)) := by
  subst hU
  exact h

end Germ

end HodgeLean.Foundations.Library.SheafLocalSystem.HigherDirectImageOpen
