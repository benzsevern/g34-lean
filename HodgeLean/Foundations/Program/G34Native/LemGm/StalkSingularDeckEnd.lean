module

public import HodgeLean.Foundations.Program.G34Native.LemGm.ActualIsotypicStalkPrym
public import HodgeLean.Foundations.Library.SheafLocalSystem.DeckPullbackConstants
public import HodgeLean.Foundations.Library.HigherDirectImage.FiniteFibres
public import HodgeLean.Foundations.Library.SheafLocalSystem.DerivedChartMove
public import HodgeLean.Foundations.Library.SheafSingular.ManifoldComparison

@[expose] public section

/-!
# `ActualFibreClassDeck` from the deck endomorphism of the hinge and g3b1b's fibre identity

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (the stalk of `R¹a_*K` at `b` is `H¹(C_b; K)` with `G` acting through
the deck maps; proof l.472, Leray `R¹a_*K = R¹π̄_*(p_*K)`). `ProperBaseChangeDeck` (g3b1b: `deckEnd`,
`FibreDeckIdentity`, `higherDirectImageStalkDeckDerived_of_fibreDeckIdentity`);
`DeckPullbackConstants.higherDirectImageStalkDeckDerived_iff`.

The named statement `ActualFibreClassDeck` (g3prime) is split into two statements at the hinge
`a : 𝒞 → B` (`actualCompactFamily`), for the deck homeomorphisms `compactDeckIso g` of `𝒞` over `a`:
* `ActualDeckEndStalkAt b g` (unit G3b-B): the deck action of `g` on the stalk `𝓡_b`, read in `R¹a_*ℚ_𝒞` through G3's
  `stalkR1Equiv` and G0's `j_*ℚ ≅ ℚ_𝒞` (`stalkConstEquiv`), is the stalk at `b` of g3b1b's `deckEnd` for the
  homeomorphism `compactDeckIso g⁻¹`;
* `ActualFibreDeckIdentityAt b g`: g3b1b's `FibreDeckIdentity` for `compactDeckIso g⁻¹` at `b` in degree `1` with
  coefficients `ℚ`.

`actualFibreClassDeckAt_of_deckEnd` proves `ActualFibreClassDeckAt b g` from the two: the fibre class of a germ is F1's
choice-free stalk isomorphism at `ℚ_𝒞` followed by `ℚ_𝒞|_{a⁻¹(b)} ≅ ℚ_{a⁻¹(b)}` (`fibreClassEquiv_eq_stalkIso`, F1's
naturality and `pullbackConstantsIso_eq`); g3b1b's reduction and g3prime's `higherDirectImageStalkDeckDerived_iff` turn
the fibre identity into the derived deck form on fibre classes; the restriction of `compactDeckIso g⁻¹` to the fibre is
g3prime's `fibreDeckMap b g` (`fibreSelfMap_compactDeckIso`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem
open HodgeLean.Foundations.Library.HigherDirectImage
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open HodgeLean.Topology.RationalSheafDerivedComparison

namespace HodgeLean.Foundations.Program.G34Native.LemGm

open MarkedCompactTotal (printedCommonWindowFamily)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

set_option quotPrecheck false in
local notation "𝓡" => ((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
  actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf

attribute [local instance] CompactParabolicFamily.curve_locallyPathConnectedSpace
attribute [local instance] StalkSingularChart.base_locallyPathConnectedSpace

namespace StalkSingularDeckEnd

/-- The constant sheaf `ℚ` on the total space `𝒞` of the hinge.
Source: Mathlib `CategoryTheory.constantSheaf`. -/
abbrev totalConstants : Sheaf (Opens.grothendieckTopology (TopCat.of actualCompactFamily.X)) AddCommGrpCat.{0} :=
  (constantSheaf (Opens.grothendieckTopology (TopCat.of actualCompactFamily.X)) AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of ℚ)

/-- `a_*` on abelian sheaves is additive (the ported instance, named at the concrete map `a`).
Source: ported `Stacks.Topology.pushforwardSheafFunctor_additive`. -/
instance compactProjection_pushforward_additive :
    (Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom actualCompactFamily.π)).Additive :=
  Stacks.Topology.pushforwardSheafFunctor_additive _

/-- **The deck homeomorphism of `𝒞` for `g`**, as an isomorphism of `TopCat` (the family field `deck`).
Source: `TopologicalCoverFamily.deck` of `printedCommonWindowFamily` (main); Mathlib `TopCat.isoOfHomeo`. -/
def compactDeckIso (g : PrintedReflectionGroup) :
    TopCat.of actualCompactFamily.X ≅ TopCat.of actualCompactFamily.X :=
  TopCat.isoOfHomeo ((F).deck g)

/-- The deck homeomorphisms lie over `a`: they act fibrewise.
Source: `TopologicalCoverFamily.deck_fibre`, `TopologicalCoverFamily.fibre`. -/
theorem compactDeckIso_hom_comp (g : PrintedReflectionGroup) :
    (compactDeckIso g).hom ≫ TopCat.ofHom actualCompactFamily.π = TopCat.ofHom actualCompactFamily.π :=
  ConcreteCategory.hom_ext _ _ fun y ↦ by
    obtain ⟨x, hx⟩ : ∃ x, ((F).fibre ((F).projection y) x).val = y :=
      ⟨((F).fibre _).symm ⟨y, rfl⟩, congrArg Subtype.val (((F).fibre _).apply_symm_apply _)⟩
    change (F).projection ((F).deck g y) = (F).projection y
    rw [← hx, (F).deck_fibre]
    exact ((F).fibre _ (g • x)).property.trans ((F).fibre _ x).property.symm

/-- The total space of the hinge is Hausdorff (the family field `hausdorff`, named at `actualCompactFamily.X`).
Source: `TopologicalCoverFamily.hausdorff` of `printedCommonWindowFamily` (main). -/
instance compactTotal_t2Space : T2Space actualCompactFamily.X :=
  (F).hausdorff

/-- `d_*` along a deck homeomorphism is additive (the ported instance, named at the concrete map).
Source: ported `Stacks.Topology.pushforwardSheafFunctor_additive`. -/
instance compactDeckIso_pushforward_additive (g : PrintedReflectionGroup) :
    (Stacks.Topology.pushforwardSheafFunctor (compactDeckIso g).hom).Additive :=
  Stacks.Topology.pushforwardSheafFunctor_additive _

/-- The pushforward along the fibre restriction of a deck homeomorphism is additive (named at the concrete map).
Source: ported `Stacks.Topology.pushforwardSheafFunctor_additive`. -/
instance compactDeckFibre_pushforward_additive (g : PrintedReflectionGroup) (b : boundary_punctured 17) :
    (Stacks.Topology.pushforwardSheafFunctor
      (ProperBaseChangeDeck.fibreSelfMap (compactDeckIso g).hom (compactDeckIso_hom_comp g) b)).Additive :=
  Stacks.Topology.pushforwardSheafFunctor_additive _

/-- A homeomorphism has no higher direct images (unit C5: proper with finite fibres).
Source: `isZero_higherDirectImage_of_finite_fibres`; Mathlib `Homeomorph.isProperMap`, `Set.Finite.preimage`. -/
theorem compactDeck_hacyc (g : PrintedReflectionGroup) : ∀ p : ℕ, 0 < p → IsZero
    (((Stacks.Topology.pushforwardSheafFunctor (compactDeckIso g).hom).rightDerived p).obj totalConstants) :=
  fun p hp ↦ isZero_higherDirectImage_of_finite_fibres (compactDeckIso g).hom ((F).deck g).isProperMap
    ((F).deck g).injective.isSeparatedMap (fun y ↦ (Set.finite_singleton y).preimage ((F).deck g).injective.injOn)
    _ p hp

/-- The restriction of a deck homeomorphism to the fibre `a⁻¹(b)` has no higher direct images (a continuous injection of
a compact Hausdorff space: proper with finite fibres).
Source: `isZero_higherDirectImage_of_finite_fibres`; Mathlib `Continuous.isProperMap`, `Set.Finite.preimage`. -/
theorem compactDeck_hacycy (g : PrintedReflectionGroup) (b : boundary_punctured 17) : ∀ p : ℕ, 0 < p → IsZero
    (((Stacks.Topology.pushforwardSheafFunctor
      (ProperBaseChangeDeck.fibreSelfMap (compactDeckIso g).hom (compactDeckIso_hom_comp g) b)).rightDerived p).obj
      ((constantSheaf (Opens.grothendieckTopology
        (TopCat.of (ProperBaseChange.fiber (TopCat.ofHom actualCompactFamily.π) b))) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of ℚ))) := by
  have : CompactSpace (ProperBaseChange.fiber (TopCat.ofHom actualCompactFamily.π) b) :=
    isCompact_iff_compactSpace.mp (actualCompactFamily.isProperMap.isCompact_preimage isCompact_singleton)
  have hinj : Function.Injective
      (ProperBaseChangeDeck.fibreSelfMap (compactDeckIso g).hom (compactDeckIso_hom_comp g) b) :=
    fun x x' hxx' ↦ Subtype.ext (((F).deck g).injective (congrArg Subtype.val hxx'))
  intro p hp
  exact isZero_higherDirectImage_of_finite_fibres _
    (ProperBaseChangeDeck.fibreSelfMap (compactDeckIso g).hom (compactDeckIso_hom_comp g) b).hom.continuous.isProperMap
    hinj.isSeparatedMap (fun y ↦ (Set.finite_singleton y).preimage hinj.injOn) _ p hp

/-- **The restriction of `compactDeckIso g⁻¹` to the fibre `a⁻¹(b)` is g3prime's `fibreDeckMap b g`** (the deck map
`curveDeckHom b g⁻¹` of `C_b` under the fibre homeomorphism).
Source: `TopologicalCoverFamily.deck_fibre`; Mathlib `Homeomorph.apply_symm_apply`. -/
theorem fibreSelfMap_compactDeckIso (b : boundary_punctured 17) (g : PrintedReflectionGroup) :
    ProperBaseChangeDeck.fibreSelfMap (compactDeckIso g⁻¹).hom (compactDeckIso_hom_comp g⁻¹) b = fibreDeckMap b g :=
  ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
    change (F).deck g⁻¹ x.1 = ((F).fibre b (g⁻¹ • ((F).fibre b).symm ⟨x.1, x.2⟩)).val
    rw [← (F).deck_fibre, Homeomorph.apply_symm_apply])

/-- **The stalk of `𝓡` in `R¹a_*ℚ_𝒞`**: G3's `stalkR1Equiv` (the stalk of `R¹a_*(j_*ℚ)` of the hinge), then the stalk of
`R¹a_*` of G0's `j_*ℚ ≅ ℚ_𝒞` (empty divisor).
Source: `StalkSingular.stalkR1Equiv`, `complementPushforwardEmptyIso`. -/
def stalkConstEquiv (b : boundary_punctured 17) :
    ToType ((𝓡).presheaf.stalk b) ≃+
      ToType ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) b).obj
        (((Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom actualCompactFamily.π)).rightDerived 1).obj
          totalConstants)) :=
  haveI := CompactParabolicBridge.total_locallyPathConnectedSpace
  (StalkSingular.stalkR1Equiv b).trans
    ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) b).mapIso
      (((Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom actualCompactFamily.π)).rightDerived 1).mapIso
        (complementPushforwardEmptyIso (F).Total))).addCommGroupIsoToAddEquiv

/-- **Unit G3b-B at `b` and `g`** (named statement): the deck action of `g` on the stalk `𝓡_b`, read in `R¹a_*ℚ_𝒞`
(`stalkConstEquiv`), is the stalk at `b` of g3b1b's deck endomorphism `deckEnd` for the deck homeomorphism
`compactDeckIso g⁻¹` (`g` acts on `p_*ℚ` by `s ↦ s ∘ (deck g)⁻¹`, C8's `pushforwardConstDeckRingHom`).
Source: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 and proof l.472 (Leray `R¹a_*K = R¹π̄_*(p_*K)`, `G` acting
through the deck maps; checked against source). -/
def ActualDeckEndStalkAt (b : boundary_punctured 17) (g : PrintedReflectionGroup) : Prop :=
  ∀ r : ToType ((𝓡).presheaf.stalk b),
    stalkConstEquiv b (MonoidAlgebra.of ℚ PrintedReflectionGroup g • r) =
      (Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) b).map
        (ProperBaseChangeDeck.deckEnd (TopCat.ofHom actualCompactFamily.π) (compactDeckIso g⁻¹)
          (compactDeckIso_hom_comp g⁻¹) (AddCommGrpCat.of ℚ) (compactDeck_hacyc g⁻¹) 1)
        (stalkConstEquiv b r)

/-- **g3b1b's fibre identity at the hinge, `b` and `g`** (named statement): `FibreDeckIdentity` for the deck
homeomorphism `compactDeckIso g⁻¹` of `𝒞` over `a`, at `b`, in degree `1`, with coefficients `ℚ`. Source: The
Stacks Project (2026 online edition), Tag 015M (the comparison of a composite of derived functors; citation not
checked against the text) and Tag 09V5 (proper base change; checked against source in F1's port), through
`ProperBaseChangeDeck.FibreDeckIdentity`. -/
def ActualFibreDeckIdentityAt (b : boundary_punctured 17) (g : PrintedReflectionGroup) : Prop :=
  ProperBaseChangeDeck.FibreDeckIdentity (f := TopCat.ofHom actualCompactFamily.π) actualCompactFamily.isProperMap
    actualCompactFamily.isSeparatedMap (compactDeckIso g⁻¹) (compactDeckIso_hom_comp g⁻¹) (AddCommGrpCat.of ℚ)
    (compactDeck_hacyc g⁻¹) b (compactDeck_hacycy g⁻¹ b) 1

/-- G3's `fibreConstantsIso b` is the restriction of G0's `j_*ℚ ≅ ℚ_𝒞` followed by F1's
`ℚ_𝒞|_{a⁻¹(b)} ≅ ℚ_{a⁻¹(b)}` (`constantSheafIsoPullback`, inverse direction).
Source: `StalkSingular.fibreConstantsIso` (definition); `SheafSingular.pullbackConstantsIso_eq`;
`constantSheafIsoConstants` (an identity). -/
theorem fibreConstantsIso_hom_eq (b : boundary_punctured 17) :
    haveI := CompactParabolicBridge.total_locallyPathConnectedSpace
    (StalkSingular.fibreConstantsIso b).hom =
      (Stacks.Topology.restrictionFunctor (TopCat.of actualCompactFamily.X) (StalkSingular.actualFibre b)).map
          (complementPushforwardEmptyIso (F).Total).hom ≫
        (TopCat.SheafCohomology.constantSheafIsoPullback
          (Stacks.subsetInclusion (TopCat.of actualCompactFamily.X) (StalkSingular.actualFibre b))).inv.app
          (AddCommGrpCat.of ℚ) := by
  have := CompactParabolicBridge.total_locallyPathConnectedSpace
  have h1 := congrArg Iso.hom (HodgeLean.Foundations.Library.SheafSingular.pullbackConstantsIso_eq
    (Stacks.subsetInclusion (TopCat.of actualCompactFamily.X) (StalkSingular.actualFibre b)) (AddCommGrpCat.of ℚ))
  have h2 : (complementPushforwardEmptyIso (F).Total ≪≫ constantSheafIsoConstants (TopCat.of (F).Total)).hom =
      (complementPushforwardEmptyIso (F).Total).hom :=
    Category.comp_id _
  exact congrArg₂ (· ≫ ·)
    (congrArg (Stacks.Topology.restrictionFunctor (TopCat.of actualCompactFamily.X) (StalkSingular.actualFibre b)).map h2)
    h1

/-- The naturality chase behind `fibreClass_stalkIso_comp`, in any category.
Source: Mathlib `CategoryTheory.Category.assoc`. -/
theorem comp_eq_of_naturality {C : Type*} [Category C] {P P' Q Q' W : C} (iJ : P ⟶ Q) (iQ : P' ⟶ Q') (e : P ⟶ P')
    (m : Q ⟶ Q') (k : Q' ⟶ W) (c : Q ⟶ W) (hnat : e ≫ iQ = iJ ≫ m) (hc : c = m ≫ k) :
    iJ ≫ c = e ≫ iQ ≫ k := by
  rw [hc, ← Category.assoc, ← hnat, Category.assoc]

/-- **The stalk step of the fibre classes, read at `ℚ_𝒞`.** F1's stalk isomorphism at `j_*ℚ` followed by
`R¹Γ(fibreConstantsIso b)` is the stalk of `R¹a_*(j_*ℚ ≅ ℚ_𝒞)`, F1's stalk isomorphism at `ℚ_𝒞`, and `R¹Γ` of
`ℚ_𝒞|_{a⁻¹(b)} ≅ ℚ_{a⁻¹(b)}` (F1's `constantSheafIsoPullback`).
Source: `ProperBaseChangeDeck.higherDirectImageStalkIso_hom_naturality` (F1's stalk isomorphism is natural in the
sheaf); `fibreConstantsIso_hom_eq`. -/
theorem fibreClass_stalkIso_comp (b : boundary_punctured 17) :
    haveI := CompactParabolicBridge.total_locallyPathConnectedSpace
    (ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom actualCompactFamily.π) b
        actualCompactFamily.isProperMap.isClosedMap
        (actualCompactFamily.isProperMap.isCompact_preimage isCompact_singleton) actualCompactFamily.isSeparatedMap 1
        (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱)).hom ≫
      ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(StalkSingular.actualFibre b))).rightDerived 1).map
        (StalkSingular.fibreConstantsIso b).hom =
    ((Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom actualCompactFamily.π)).rightDerived 1 ⋙
        Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) b).map
        (complementPushforwardEmptyIso (F).Total).hom ≫
      (ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom actualCompactFamily.π) b
        actualCompactFamily.isProperMap.isClosedMap
        (actualCompactFamily.isProperMap.isCompact_preimage isCompact_singleton) actualCompactFamily.isSeparatedMap 1
        totalConstants).hom ≫
      ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(StalkSingular.actualFibre b))).rightDerived 1).map
        ((TopCat.SheafCohomology.constantSheafIsoPullback
          (Stacks.subsetInclusion (TopCat.of actualCompactFamily.X) (StalkSingular.actualFibre b))).inv.app
          (AddCommGrpCat.of ℚ)) := by
  have := CompactParabolicBridge.total_locallyPathConnectedSpace
  have hnat := ProperBaseChangeDeck.higherDirectImageStalkIso_hom_naturality (f := TopCat.ofHom actualCompactFamily.π) b
    actualCompactFamily.isProperMap.isClosedMap
    (actualCompactFamily.isProperMap.isCompact_preimage isCompact_singleton) actualCompactFamily.isSeparatedMap 1
    (complementPushforwardEmptyIso (F).Total).hom
  exact comp_eq_of_naturality _ _ _ _ _ _ hnat
    ((congrArg ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(StalkSingular.actualFibre b))).rightDerived 1).map
      (fibreConstantsIso_hom_eq b)).trans (CategoryTheory.Functor.map_comp _ _ _))

set_option maxRecDepth 8000 in
/-- **The fibre class of a germ, read at `ℚ_𝒞`**: `fibreClassEquiv b r` is F1's stalk isomorphism at `ℚ_𝒞` applied to
`stalkConstEquiv b r`, followed by `R¹Γ` of `ℚ_𝒞|_{a⁻¹(b)} ≅ ℚ_{a⁻¹(b)}`.
Source: `fibreClass_stalkIso_comp`; `StalkSingularNatural.fibreClassEquiv`, `stalkConstEquiv` (definitions). -/
theorem fibreClassEquiv_eq_stalkIso (b : boundary_punctured 17) (r : ToType ((𝓡).presheaf.stalk b)) :
    StalkSingularNatural.fibreClassEquiv b r =
      ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(StalkSingular.actualFibre b))).rightDerived 1).map
        ((TopCat.SheafCohomology.constantSheafIsoPullback
          (Stacks.subsetInclusion (TopCat.of actualCompactFamily.X) (StalkSingular.actualFibre b))).inv.app
          (AddCommGrpCat.of ℚ))
        ((ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom actualCompactFamily.π) b
          actualCompactFamily.isProperMap.isClosedMap
          (actualCompactFamily.isProperMap.isCompact_preimage isCompact_singleton)
          actualCompactFamily.isSeparatedMap 1 totalConstants).hom (stalkConstEquiv b r)) :=
  ConcreteCategory.congr_hom (fibreClass_stalkIso_comp b) (StalkSingular.stalkR1Equiv b r)

/-- The diagram chase behind `actualFibreClassDeckAt_of_deckEnd`, for abelian groups: if the fibre class is `A ∘ S ∘ s`,
the deck action reads as `E` through `s`, `E` commutes with `S` up to `A ≫ D ≫ A'`, and `A' ≫ A = 𝟙`, then the fibre
class of `x` is `D` of the fibre class of `r`.
Source: Mathlib `CategoryTheory.comp_apply`, `CategoryTheory.id_apply`. -/
theorem fibreClass_deck_step {P Q W : AddCommGrpCat.{0}} {M : Type*} (s : M → P) (fc : M → W) (S : P ⟶ Q)
    (A : Q ⟶ W) (A' : W ⟶ Q) (hAA : A' ≫ A = 𝟙 W) (E : P ⟶ P) (D D' : W ⟶ W) (hD : D = D')
    (hfc : ∀ x, fc x = A (S (s x))) (x r : M) (hB : s x = E (s r)) (hiff : E ≫ S = S ≫ A ≫ D ≫ A') :
    fc x = D' (fc r) := by
  subst hD
  rw [hfc, hfc, hB, ← CategoryTheory.comp_apply E S, hiff]
  simp only [CategoryTheory.comp_apply]
  rw [← CategoryTheory.comp_apply A' A, hAA, CategoryTheory.id_apply]

set_option maxRecDepth 8000 in
/-- **`ActualFibreClassDeckAt b g` from unit G3b-B and g3b1b's fibre identity at the hinge.** The fibre identity gives
g3b1b's derived deck form (`higherDirectImageStalkDeckDerived_of_fibreDeckIdentity`), which g3prime's
`higherDirectImageStalkDeckDerived_iff` writes with the ported pullback map along the fibre restriction of the deck map;
through `fibreClassEquiv_eq_stalkIso` the two readings of the constants on the fibre cancel (`fibreClass_deck_step`),
and the fibre restriction is `fibreDeckMap b g` (`fibreSelfMap_compactDeckIso`).
Source: `ProperBaseChangeDeck.higherDirectImageStalkDeckDerived_of_fibreDeckIdentity`,
`DeckPullbackConstants.higherDirectImageStalkDeckDerived_iff`, `fibreClassEquiv_eq_stalkIso`,
`fibreSelfMap_compactDeckIso`, `DerivedChartMove.derivedCohomologyMap_constantsFMap_congr`. -/
theorem actualFibreClassDeckAt_of_deckEnd (b : boundary_punctured 17) (g : PrintedReflectionGroup)
    (hB : ActualDeckEndStalkAt b g) (hF : ActualFibreDeckIdentityAt b g) : ActualFibreClassDeckAt b g := by
  have hder := ProperBaseChangeDeck.higherDirectImageStalkDeckDerived_of_fibreDeckIdentity
    (f := TopCat.ofHom actualCompactFamily.π) actualCompactFamily.isProperMap actualCompactFamily.isSeparatedMap
    (compactDeckIso g⁻¹) (compactDeckIso_hom_comp g⁻¹) (AddCommGrpCat.of ℚ) (compactDeck_hacyc g⁻¹) b
    (compactDeck_hacycy g⁻¹ b) 1 hF
  have hiff := (DeckPullbackConstants.higherDirectImageStalkDeckDerived_iff
    (f := TopCat.ofHom actualCompactFamily.π) actualCompactFamily.isProperMap actualCompactFamily.isSeparatedMap
    (compactDeckIso g⁻¹) (compactDeckIso_hom_comp g⁻¹) (compactDeck_hacyc g⁻¹) b (compactDeck_hacycy g⁻¹ b) 1).1 hder
  have hAA : ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(StalkSingular.actualFibre b))).rightDerived 1).map
        ((TopCat.SheafCohomology.constantSheafIsoPullback
          (Stacks.subsetInclusion (TopCat.of actualCompactFamily.X) (StalkSingular.actualFibre b))).hom.app
          (AddCommGrpCat.of ℚ)) ≫
      ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(StalkSingular.actualFibre b))).rightDerived 1).map
        ((TopCat.SheafCohomology.constantSheafIsoPullback
          (Stacks.subsetInclusion (TopCat.of actualCompactFamily.X) (StalkSingular.actualFibre b))).inv.app
          (AddCommGrpCat.of ℚ)) = 𝟙 _ :=
    (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(StalkSingular.actualFibre b))).rightDerived 1).map
        (Iso.hom_inv_id_app _ _)).trans (CategoryTheory.Functor.map_id _ _))
  exact fun r ↦ fibreClass_deck_step (stalkConstEquiv b) (StalkSingularNatural.fibreClassEquiv b) _ _ _ hAA _ _ _
    (DerivedChartMove.derivedCohomologyMap_constantsFMap_congr (fibreSelfMap_compactDeckIso b g) 1)
    (fibreClassEquiv_eq_stalkIso b) _ r (hB r) hiff

/-- **`ActualFibreClassDeck` from unit G3b-B and g3b1b's fibre identity at the hinge**, at every point and every group
element.
Source: `actualFibreClassDeckAt_of_deckEnd`. -/
theorem actualFibreClassDeck_of_deckEnd (hB : ∀ b g, ActualDeckEndStalkAt b g)
    (hF : ∀ b g, ActualFibreDeckIdentityAt b g) : ActualFibreClassDeck :=
  fun b g ↦ actualFibreClassDeckAt_of_deckEnd b g (hB b g) (hF b g)

/-- **C17's conclusion from unit G3b-B and g3b1b's fibre identity at the hinge**: the conclusion of
`IsotypicPrymProofs.isotypicR1_fibreIdentification_aux`.
Source: `actualFibreClassDeck_of_deckEnd`,
`IsotypicStalkPrymAssembly.isotypicR1_fibreIdentification_of_fibreClassDeck`. -/
theorem isotypicR1_fibreIdentification_of_deckEnd (hB : ∀ b g, ActualDeckEndStalkAt b g)
    (hF : ∀ b g, ActualFibreDeckIdentityAt b g) (walks : HasWalks (compactDeck (F))) (V : Type) [AddCommGroup V]
    [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V] (hV : RationalSigmaModule V)
    (𝓐 : SheafModuleStructure ℚ
      ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj (𝓡))) :
    Nonempty (FibreIdentification 𝓐.sheaf
      (PrymCohomology.prymCohomology actualCover actualMonodromy walks)) :=
  IsotypicStalkPrymAssembly.isotypicR1_fibreIdentification_of_fibreClassDeck (actualFibreClassDeck_of_deckEnd hB hF)
    walks V hV 𝓐

end StalkSingularDeckEnd

end HodgeLean.Foundations.Program.G34Native.LemGm

#print axioms HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingularDeckEnd.actualFibreClassDeckAt_of_deckEnd
#print axioms HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingularDeckEnd.isotypicR1_fibreIdentification_of_deckEnd
