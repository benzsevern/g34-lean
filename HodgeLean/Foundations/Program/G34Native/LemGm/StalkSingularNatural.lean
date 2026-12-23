module

public import HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingularDerived
public import HodgeLean.Foundations.Library.SheafLocalSystem.DerivedChartMoveEmpty

@[expose] public section

/-!
# G3′: the choice-free stalk comparison at the actual family, point-indexed

PAPER: weil-qsqrt3-v1.5.tex, §8.1, Lemma `lem:gm`, l.466-473 (the stalk of `R¹a_*K` at `b` is `H¹(C_b; K)`,
compatibly with transport and the deck action).
The comparison at the actual family combines the stalk step, the choice-free `higherDirectImageStalkIso`, the transport
`rightDerivedSectionsIsoOfHomeo` along the fibre homeomorphism at a sheaf-level `fibreModelIso`, then κ⁻¹; and the
chart independence through `ChartMoveDerived` (`actualStalkDerivedChartIso`, `actualChartCoordinateIso`).

For `b` in the base and `C_b = (centreCover b).C`:

* `StalkSingularNatural.fibreModelIso b : e⁻¹^*(ι_b^*(j_*ℚ)) ≅ ℚ_{C_b}` for the fibre homeomorphism
  `e = (StalkSingular.fibreIso b).symm : a⁻¹(b) ≅ C_b` (G3's `fibreConstantsIso`, then C18);
* `StalkSingularNatural.actualStalkDerivedIso b`: the stalk of `R¹a_*(j_*ℚ)` at `b` is `R¹Γ(C_b, ℚ)`, choice-free;
* `actualStalkSingularNatural b : 𝓡_b ≃+ H¹(C_b; ℚ)` (**G3′**): G3's stalk step `stalkR1Equiv`, then
  `actualStalkDerivedIso b`, then κ⁻¹ on the curve (`DerivedChartMoveEmpty.manifoldSingularEquiv`). No chart and no
  `Sheaf.H`;
* `actualChartModelSingularNatural a : R¹Γ(Z_a, j_*ℚ) ≃+ H¹(C_a; ℚ)` and `actualStalkSingularNaturalAt a x hx`: the
  same comparison read through the chart at `a` (g4a2's `actualStalkSingularDerivedAt` with its model-fibre choice
  replaced by κ⁻¹);
* `actualStalkSingularNaturalAt_eq` (**chart independence**): `actualStalkSingularNaturalAt a x hx =
  actualStalkSingularNatural x` for every chart centre `a` and `x ∈ V_a`, from the derived chart move
  (`DerivedChartMove.rightDerivedSectionsIsoOfHomeo_constants_move`, with its coefficient hypothesis
  `DerivedChartMoveEmpty.modelPullbackIso_trans_emptyConstantsIso`) and κ's naturality (natcomp N2, through
  `manifoldSingularEquiv_derivedCohomologyMap`);
* `actualStalkSingularNatural_chartFiberEquivDerived` (**G4a, second statement, derived form, point-indexed**): for a
  rational form `H` and matching germs, `actualStalkSingularNatural x r` is the singular pullback along the fibre
  coordinate `C_x ≅ C_a` of `actualChartModelSingularNatural a (chartFiberEquivDerived actualCompactFamily H a x hx v)`.
  No chart-independence hypothesis.

g4a2's `ActualStalkSingularChartIndependent` (through `sheafHIsoRightDerivedSections` at two model fibres) is not used
and keeps no body: its two sides carry unrelated choices. Its role is taken by `actualStalkSingularNaturalAt_eq`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem
open HodgeLean.Foundations.Library.HigherDirectImage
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

namespace StalkSingularNatural

/-- **The fibre model isomorphism**: along the fibre homeomorphism `e = (fibreIso b).symm : a⁻¹(b) ≅ C_b`, the inverse
image of the restriction of `j_*ℚ` to `a⁻¹(b)` is the constant sheaf `ℚ` on `C_b`: `e⁻¹^*` of G3's
`fibreConstantsIso b`, then C18's `e⁻¹^*ℚ ≅ ℚ`.
Source: `StalkSingular.fibreConstantsIso` (unit G0's `complementPushforwardEmptyIso`);
`HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso`. -/
def fibreModelIso (b : boundary_punctured 17) :
    (Stacks.Cohomology.AbelianColimit.sheafPullback (StalkSingular.fibreIso b).symm.inv).obj
        ((Stacks.Topology.restrictionFunctor (TopCat.of actualCompactFamily.X) (StalkSingular.actualFibre b)).obj
          (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱)) ≅
      HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) :=
  (Stacks.Cohomology.AbelianColimit.sheafPullback (StalkSingular.fibreIso b).symm.inv).mapIso
      (StalkSingular.fibreConstantsIso b) ≪≫
    HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso (StalkSingular.fibreIso b).symm.inv
      (AddCommGrpCat.of ℚ)

/-- **The stalk of `R¹a_*(j_*ℚ)` at `b` is `R¹Γ(C_b, ℚ)`, choice-free**: F1's derived proper base change at `b`, then
main's transport along the fibre homeomorphism at `fibreModelIso b`.
Source: The Stacks Project (2026 online edition), Tag 09V5 (F1's `ProperBaseChange.higherDirectImageStalkIso`; checked
against source in F1's port); `ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo`; `fibreModelIso`. -/
def actualStalkDerivedIso (b : boundary_punctured 17) :
    (Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) b).obj
        (parabolicHigherDirectImage actualCompactFamily 1) ≅
      ((Stacks.Topology.sectionsFunctor (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C)).rightDerived 1).obj
        (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C)) :=
  ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom actualCompactFamily.π) b
      actualCompactFamily.isProperMap.isClosedMap
      (actualCompactFamily.isProperMap.isCompact_preimage isCompact_singleton) actualCompactFamily.isSeparatedMap 1
      (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱) ≪≫
    ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo (StalkSingular.fibreIso b).symm _ _ (fibreModelIso b) 1

/-- **The coefficient hypothesis of the chart move at the actual chart**: for the chart at `a` re-centred at `x`,
fpbc2's `modelPullbackIso` followed by unit G0's `j_*ℚ ≅ ℚ` on `C_a` is the inverse image of G3's
`fibreConstantsIso x` followed by C18.
Source: `DerivedChartMoveEmpty.modelPullbackIso_trans_emptyConstantsIso` at the product chart `actualLocalProduct a`. -/
theorem chartCoefficient (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V) :
    ParabolicFibreDerived.ParabolicChartDerived.modelPullbackIso ((actualCompactFamily.chart a).recenter x hx) ≪≫
        ParabolicFibreBaseChangeEmpty.emptyConstantsIso (MarkedFullBaseGlobalSheet.centreCover a).C =
      (Stacks.Cohomology.AbelianColimit.sheafPullback ((actualCompactFamily.chart a).recenter x hx).fiberIso.inv).mapIso
          (StalkSingular.fibreConstantsIso x) ≪≫
        HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
          ((actualCompactFamily.chart a).recenter x hx).fiberIso.inv (AddCommGrpCat.of ℚ) :=
  haveI := CompactParabolicBridge.total_locallyPathConnectedSpace
  DerivedChartMoveEmpty.modelPullbackIso_trans_emptyConstantsIso (actualLocalProduct a) x hx

/-- **The chart move at the actual family, morphism form**: for `x ∈ V_a`, the choice-free stalk isomorphism
`actualStalkDerivedIso x` is g4a2's chart form `actualStalkDerivedChartIso a x hx`, then `R¹Γ(C_a, j_*ℚ ≅ ℚ)`, then
the pullback map along the fibre coordinate `C_x ≅ C_a`.
Source: `DerivedChartMove.rightDerivedSectionsIsoOfHomeo_constants_move` (natcomp N4, N5); `chartCoefficient`. -/
theorem actualStalkDerivedIso_hom_eq_chart (a x : boundary_punctured 17)
    (hx : x ∈ (actualCompactFamily.chart a).V) :
    (actualStalkDerivedIso x).hom =
      (actualStalkDerivedChartIso a x hx).hom ≫
        ((Stacks.Topology.sectionsFunctor (TopCat.of (actualCompactFamily.chart a).Z)).rightDerived 1).map
          (ParabolicFibreBaseChangeEmpty.emptyConstantsIso (MarkedFullBaseGlobalSheet.centreCover a).C).hom ≫
        Stacks.Cohomology.SpectralLimit.derivedCohomologyMap (actualChartCoordinateIso a x hx).hom
          (constantsFMap (actualChartCoordinateIso a x hx).hom) ⊤ ⊤ le_top 1 :=
  (congrArg (fun g ↦ (ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom actualCompactFamily.π) x
      actualCompactFamily.isProperMap.isClosedMap
      (actualCompactFamily.isProperMap.isCompact_preimage isCompact_singleton) actualCompactFamily.isSeparatedMap 1
      (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱)).hom ≫ g)
    (DerivedChartMove.rightDerivedSectionsIsoOfHomeo_constants_move (StalkSingular.fibreIso x).symm
      ((actualCompactFamily.chart a).recenter x hx).fiberIso _ (StalkSingular.fibreConstantsIso x) _
      (ParabolicFibreDerived.ParabolicChartDerived.modelPullbackIso ((actualCompactFamily.chart a).recenter x hx))
      (ParabolicFibreBaseChangeEmpty.emptyConstantsIso (MarkedFullBaseGlobalSheet.centreCover a).C)
      (chartCoefficient a x hx) 1)).trans (Category.assoc _ _ _).symm

/-- **The fibre class of a germ**: `𝓡_b ≃+ R¹Γ(a⁻¹(b), ℚ)`, G3's stalk step, F1's choice-free proper base change at
`b`, and G3's `fibreConstantsIso b` on derived sections. The deck action on the fibre is read on this group.
Source: `StalkSingular.stalkR1Equiv`; The Stacks Project (2026 online edition), Tag 09V5 (F1's
`ProperBaseChange.higherDirectImageStalkIso`); `StalkSingular.fibreConstantsIso`. -/
def fibreClassEquiv (b : boundary_punctured 17) :
    ToType ((𝓡).presheaf.stalk b) ≃+
      ToType (((Stacks.Topology.sectionsFunctor (TopCat.of ↥(StalkSingular.actualFibre b))).rightDerived 1).obj
        (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of ↥(StalkSingular.actualFibre b)))) :=
  (StalkSingular.stalkR1Equiv b).trans
    ((ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom actualCompactFamily.π) b
        actualCompactFamily.isProperMap.isClosedMap
        (actualCompactFamily.isProperMap.isCompact_preimage isCompact_singleton) actualCompactFamily.isSeparatedMap 1
        (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱) ≪≫
      ((Stacks.Topology.sectionsFunctor (TopCat.of ↥(StalkSingular.actualFibre b))).rightDerived 1).mapIso
        (StalkSingular.fibreConstantsIso b)).addCommGroupIsoToAddEquiv)

end StalkSingularNatural

/-- **G3′: the choice-free stalk comparison at the actual family.** The stalk at `b` of the sheaf of `ℚ[G]`-modules
`𝓡 = R¹π̄_*(p_*ℚ)` is, as an abelian group, the rational singular cohomology `H¹(C_b; ℚ)`: G3's stalk step, F1's
choice-free proper base change at `b`, main's transport along the fibre homeomorphism `a⁻¹(b) ≅ C_b`, and κ⁻¹ on the
curve. Point-indexed: no chart.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, TeX l.466-473 (the stalk of `R¹a_*K` at `b`
is `H¹(C_b; K)`; checked against source); `StalkSingular.stalkR1Equiv`, `StalkSingularNatural.actualStalkDerivedIso`;
Bredon, Sheaf Theory, second edition (1997), §III.1, citation not checked against the text (through natcomp's κ,
`DerivedChartMoveEmpty.manifoldSingularEquiv`). -/
def actualStalkSingularNatural (b : boundary_punctured 17) :
    ToType ((𝓡).presheaf.stalk b) ≃+
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1 :=
  (StalkSingular.stalkR1Equiv b).trans
    ((StalkSingularNatural.actualStalkDerivedIso b).addCommGroupIsoToAddEquiv.trans
      (DerivedChartMoveEmpty.manifoldSingularEquiv (E := ℂ)
        (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1))

/-- **The model of the chart at `a`, through κ**: `R¹Γ(C_a, j_*ℚ) ≃+ H¹(C_a; ℚ)`, unit G0's `j_*ℚ ≅ ℚ` on derived
sections, then κ⁻¹ on the curve `C_a`. Choice-free (replaces the `sheafHIsoRightDerivedSections` step of g4a2's
`actualChartModelSingularDerived`). Source: `ParabolicFibreBaseChangeEmpty.emptyConstantsIso`; Bredon, Sheaf Theory,
second edition (1997), §III.1, citation not checked against the text (through
`DerivedChartMoveEmpty.manifoldSingularEquiv`). -/
def actualChartModelSingularNatural (a : boundary_punctured 17) :
    ToType (((Stacks.Topology.sectionsFunctor (TopCat.of (actualCompactFamily.chart a).Z)).rightDerived 1).obj
        (complementPushforward (actualCompactFamily.chart a).DZ (actualCompactFamily.chart a).𝒱Z)) ≃+
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C) 1 :=
  (((Stacks.Topology.sectionsFunctor (TopCat.of (actualCompactFamily.chart a).Z)).rightDerived 1).mapIso
      (ParabolicFibreBaseChangeEmpty.emptyConstantsIso
        (MarkedFullBaseGlobalSheet.centreCover a).C)).addCommGroupIsoToAddEquiv.trans
    (DerivedChartMoveEmpty.manifoldSingularEquiv (E := ℂ) (TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C) 1)

/-- **G3′ through the chart at `a`.** For `x ∈ V_a`: G3's stalk step, g4a2's choice-free `actualStalkDerivedChartIso
a x hx`, the model comparison `actualChartModelSingularNatural a` at `C_a`, and the singular pullback along the fibre
coordinate `C_x ≅ C_a`.
Source: `StalkSingular.stalkR1Equiv`, `actualStalkDerivedChartIso`, `actualChartModelSingularNatural`,
`StalkSingularChart.cohomologyMapEquiv`. -/
def actualStalkSingularNaturalAt (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V) :
    ToType ((𝓡).presheaf.stalk x) ≃+
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover x).C) 1 :=
  (StalkSingular.stalkR1Equiv x).trans
    ((actualStalkDerivedChartIso a x hx).addCommGroupIsoToAddEquiv.trans
      ((actualChartModelSingularNatural a).trans
        (StalkSingularChart.cohomologyMapEquiv (actualChartCoordinateIso a x hx) 1).toAddEquiv))

set_option maxRecDepth 8000 in
/-- `actualStalkSingularNatural` evaluated as the composite of its three steps.
Source: `actualStalkSingularNatural` (definition); Mathlib `AddEquiv.trans_apply`. -/
theorem actualStalkSingularNatural_apply (b : boundary_punctured 17) (r : ToType ((𝓡).presheaf.stalk b)) :
    actualStalkSingularNatural b r =
      DerivedChartMoveEmpty.manifoldSingularEquiv (E := ℂ) (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1
        ((StalkSingularNatural.actualStalkDerivedIso b).hom (StalkSingular.stalkR1Equiv b r)) :=
  (AddEquiv.trans_apply _ _ r).trans (AddEquiv.trans_apply _ _ _)

/-- `actualChartModelSingularNatural` evaluated.
Source: `actualChartModelSingularNatural` (definition); Mathlib `AddEquiv.trans_apply`. -/
theorem actualChartModelSingularNatural_apply (a : boundary_punctured 17)
    (y : ToType (((Stacks.Topology.sectionsFunctor (TopCat.of (actualCompactFamily.chart a).Z)).rightDerived 1).obj
      (complementPushforward (actualCompactFamily.chart a).DZ (actualCompactFamily.chart a).𝒱Z))) :
    actualChartModelSingularNatural a y =
      DerivedChartMoveEmpty.manifoldSingularEquiv (E := ℂ) (TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C) 1
        ((((Stacks.Topology.sectionsFunctor (TopCat.of (actualCompactFamily.chart a).Z)).rightDerived 1).map
          (ParabolicFibreBaseChangeEmpty.emptyConstantsIso (MarkedFullBaseGlobalSheet.centreCover a).C).hom) y) :=
  AddEquiv.trans_apply _ _ y

set_option maxRecDepth 8000 in
/-- `actualStalkSingularNaturalAt` evaluated as the composite of its four steps.
Source: `actualStalkSingularNaturalAt` (definition); Mathlib `AddEquiv.trans_apply`. -/
theorem actualStalkSingularNaturalAt_apply (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V)
    (r : ToType ((𝓡).presheaf.stalk x)) :
    actualStalkSingularNaturalAt a x hx r =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom
        (actualChartModelSingularNatural a
          ((actualStalkDerivedChartIso a x hx).addCommGroupIsoToAddEquiv (StalkSingular.stalkR1Equiv x r))) :=
  (AddEquiv.trans_apply _ _ r).trans
    ((AddEquiv.trans_apply _ _ _).trans (AddEquiv.trans_apply _ _ _))

/-- **Chart independence of G3′.** For every chart centre `a` and `x ∈ V_a`, G3′ read through the chart at `a` is the
point-indexed G3′ at `x`. Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, proof of Lemma 2.2, p. 7 (the
fibre identification does not depend on the chart; citation not checked against the text);
`StalkSingularNatural.actualStalkDerivedIso_hom_eq_chart` (the derived chart move),
`DerivedChartMoveEmpty.manifoldSingularEquiv_derivedCohomologyMap` (natcomp N2). -/
theorem actualStalkSingularNaturalAt_eq (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V) :
    actualStalkSingularNaturalAt a x hx = actualStalkSingularNatural x := by
  refine AddEquiv.ext fun r ↦ ?_
  refine (actualStalkSingularNaturalAt_apply a x hx r).trans ?_
  refine Eq.trans ?_ (actualStalkSingularNatural_apply x r).symm
  refine Eq.trans ?_ (congrArg (DerivedChartMoveEmpty.manifoldSingularEquiv (E := ℂ)
    (TopCat.of (MarkedFullBaseGlobalSheet.centreCover x).C) 1)
    (ConcreteCategory.congr_hom (StalkSingularNatural.actualStalkDerivedIso_hom_eq_chart a x hx)
      (StalkSingular.stalkR1Equiv x r))).symm
  exact ((congrArg (fun t ↦ AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom t)
      (actualChartModelSingularNatural_apply a _)).trans
    (DerivedChartMoveEmpty.manifoldSingularEquiv_derivedCohomologyMap (E := ℂ) (E' := ℂ)
      (X := TopCat.of (MarkedFullBaseGlobalSheet.centreCover x).C)
      (Y := TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C)
      (actualChartCoordinateIso a x hx).hom 1 _).symm)

/-- **G4a, second statement, derived form, point-indexed.** Let `H` be a rational form of `R¹a_*(j_*ℚ)`, `a` a chart
centre, `x ∈ V_a`, and `r ∈ 𝓡_x`, `v ∈ H_x` germs with the same image in the stalk of `R¹a_*(j_*ℚ)` (`hv`). Then G3′
sends `r` to the singular pullback along the fibre coordinate `C_x ≅ C_a` of
`actualChartModelSingularNatural a (chartFiberEquivDerived actualCompactFamily H a x hx v)`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, TeX l.466-473 (checked against source);
`actualStalkSingularNaturalAt_eq`, `actualStalkSingularNaturalAt_apply`, g4a2's `chartFiberEquivDerived_apply`. -/
theorem actualStalkSingularNatural_chartFiberEquivDerived
    (H : LocallyConstantHigherDirectImage actualCompactFamily 1)
    (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V) (r : ToType ((𝓡).presheaf.stalk x))
    (v : (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x)
    (hv : StalkSingular.stalkR1Equiv x r =
      ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) x).mapIso
        H.iso).addCommGroupIsoToAddEquiv (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x v)) :
    actualStalkSingularNatural x r =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom
        (actualChartModelSingularNatural a
          (ParabolicFibreDerived.chartFiberEquivDerived actualCompactFamily H a x hx v)) :=
  (congrArg (fun e ↦ e r) (actualStalkSingularNaturalAt_eq a x hx)).symm.trans
    ((actualStalkSingularNaturalAt_apply a x hx r).trans
      ((congrArg (fun t ↦ AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom
        (actualChartModelSingularNatural a ((actualStalkDerivedChartIso a x hx).addCommGroupIsoToAddEquiv t))) hv).trans
        (congrArg (fun t ↦ AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom
          (actualChartModelSingularNatural a t)) (chartFiberEquivDerived_apply H a x hx v).symm)))

namespace StalkSingularNatural

set_option maxRecDepth 8000 in
/-- **G3′ through the fibre class**: G3′ is the fibre class, then the transport along `a⁻¹(b) ≅ C_b` at C18's
inverse image of the constants, then κ⁻¹ on `C_b`.
Source: `RightDerivedHomeoNaturality.rightDerivedSectionsIsoOfHomeo_naturality` (natcomp N5); definitions of
`actualStalkSingularNatural`, `fibreClassEquiv`, `fibreModelIso`. -/
theorem actualStalkSingularNatural_eq_fibreClass (b : boundary_punctured 17) (r : ToType ((𝓡).presheaf.stalk b)) :
    actualStalkSingularNatural b r =
      DerivedChartMoveEmpty.manifoldSingularEquiv (E := ℂ) (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1
        ((ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo (StalkSingular.fibreIso b).symm
          (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of ↥(StalkSingular.actualFibre b)))
          (HodgeLean.Topology.RationalSheafComparison.constants
            (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C))
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso (StalkSingular.fibreIso b).symm.inv
            (AddCommGrpCat.of ℚ)) 1).hom (fibreClassEquiv b r)) :=
  (actualStalkSingularNatural_apply b r).trans
    (congrArg (DerivedChartMoveEmpty.manifoldSingularEquiv (E := ℂ)
      (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1)
      (ConcreteCategory.congr_hom (congrArg Iso.hom
        (RightDerivedHomeoNaturality.rightDerivedSectionsIsoOfHomeo_naturality
          (TopCat.of ↥(StalkSingular.actualFibre b)) (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C)
          (StalkSingular.fibreIso b).symm _
          (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of ↥(StalkSingular.actualFibre b)))
          (HodgeLean.Topology.RationalSheafComparison.constants
            (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C))
          (StalkSingular.fibreConstantsIso b)
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso (StalkSingular.fibreIso b).symm.inv
            (AddCommGrpCat.of ℚ)) 1))
        ((ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom actualCompactFamily.π) b
          actualCompactFamily.isProperMap.isClosedMap
          (actualCompactFamily.isProperMap.isCompact_preimage isCompact_singleton) actualCompactFamily.isSeparatedMap 1
          (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱)).hom (StalkSingular.stalkR1Equiv b r))))

end StalkSingularNatural

/-- **The deck form of G3′ (G3b-1b′ at the actual family).** Let `g ∈ G`, `dT` a self-map of the fibre `a⁻¹(b)` that
corresponds to the deck map `curveDeckHom b g` of `C_b` under the fibre homeomorphism (`h`), and `r, r'` germs of `𝓡` at
`b` whose fibre classes differ by the pullback map along `dT` (`hr`). Then G3′ sends `r'` to the singular pullback along
the deck map of G3′ of `r`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, TeX l.466-473 (`G` acts on `H¹(C_b; K)` through
the deck maps; checked against source); `actualStalkSingularNatural_eq_fibreClass`,
`DerivedChartMoveEmpty.manifoldSingularEquiv_transport_deck` (natcomp N2, N4). -/
theorem actualStalkSingularNatural_deck (b : boundary_punctured 17) (g : PrintedReflectionGroup)
    (dT : TopCat.of ↥(StalkSingular.actualFibre b) ⟶ TopCat.of ↥(StalkSingular.actualFibre b))
    (h : curveDeckHom b g ≫ (StalkSingular.fibreIso b).hom = (StalkSingular.fibreIso b).hom ≫ dT)
    (r r' : ToType ((𝓡).presheaf.stalk b))
    (hr : StalkSingularNatural.fibreClassEquiv b r' =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap dT (constantsFMap dT) ⊤ ⊤ le_top 1
        (StalkSingularNatural.fibreClassEquiv b r)) :
    actualStalkSingularNatural b r' =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 (curveDeckHom b g) (actualStalkSingularNatural b r) :=
  (StalkSingularNatural.actualStalkSingularNatural_eq_fibreClass b r').trans
    ((congrArg (fun t ↦ DerivedChartMoveEmpty.manifoldSingularEquiv (E := ℂ)
      (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1
        ((ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo (StalkSingular.fibreIso b).symm
          (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of ↥(StalkSingular.actualFibre b)))
          (HodgeLean.Topology.RationalSheafComparison.constants
            (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C))
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso (StalkSingular.fibreIso b).symm.inv
            (AddCommGrpCat.of ℚ)) 1).hom t)) hr).trans
      ((DerivedChartMoveEmpty.manifoldSingularEquiv_transport_deck (E := ℂ) (StalkSingular.fibreIso b).symm dT
        (curveDeckHom b g) h _).trans
        (congrArg (AlgebraicTopology.Singular.cohomologyMap ℚ 1 (curveDeckHom b g))
          (StalkSingularNatural.actualStalkSingularNatural_eq_fibreClass b r).symm)))

end HodgeLean.Foundations.Program.G34Native.LemGm
