module

public import HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingularChart
public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFibreDerived

@[expose] public section

/-!
# A stalk comparison through the derived fibre identification

PAPER: weil-qsqrt3-v1.5.tex, §8.1, Lemma `lem:gm`, l.466-473 (the stalk of `R¹a_*K` at `b` is `H¹(C_b; K)`).
`actualStalkSingular` passes through `higherDirectImageStalkIsoSheafH`, which ends with the per-fibre
`Classical.choice` of `ProperBaseChange.sheafHIsoRightDerivedSections` at `a⁻¹(b)`, so flatness is not available for
it. G3′ reads the stalk through F1's choice-free `higherDirectImageStalkIso` and fpbc2's derived chart
identification, and takes the one sheaf-to-singular comparison at the model fibre `C_a` of a chart, moved to `x` by
the chart homeomorphism (functorial singular pullback). G4a's second statement is then stated against
`chartFiberEquivDerived`.

For a chart centre `a` and `x ∈ V_a`:

* `actualChartModelSingularDerived a : R¹Γ(C_a, j_*ℚ) ≃+ H¹(C_a; ℚ)`: the comparison
  `sheafHIsoRightDerivedSections` at the model fibre `C_a` (one choice, at `C_a`), then `actualChartModelSingular a`;
* `actualStalkSingularDerivedAt a x hx : 𝓡_x ≃+ H¹(C_x; ℚ)` (**G3′ through the chart at `a`**): G3's stalk step
  `stalkR1Equiv`, F1's choice-free `higherDirectImageStalkIso` at `x`, fpbc2's `chartFiberDerivedModelIso` of the
  chart at `a` re-centred at `x`, `actualChartModelSingularDerived a`, and the singular pullback along the fibre
  coordinate `C_x ≅ C_a` (`actualChartCoordinateIso`);
* `actualStalkSingularDerived x` (**G3′**): the same through the chart centred at `x` itself;
* `actualStalkSingularDerivedAt_chartFiberEquivDerived` (**G4a, second statement, derived form, at a chart**): for a
  rational form `H` and matching germs, `actualStalkSingularDerivedAt a x hx r` is the singular pullback along the
  fibre coordinate of `actualChartModelSingularDerived a (chartFiberEquivDerived actualCompactFamily H a x hx v)`.
  No hypothesis: both sides are the same composite;
* `ActualStalkSingularChartIndependent` (**the named missing statement**): `actualStalkSingularDerivedAt a x hx =
  actualStalkSingularDerived x` for every chart centre `a` and `x ∈ V_a`;
* `actualStalkSingularDerived_chartFiberEquivDerived`: the point-indexed G4a statement, from
  `ActualStalkSingularChartIndependent`.

DECIDED: the chart independence is left as the named missing statement. The two
sides take `sheafHIsoRightDerivedSections` at the different spaces `C_a` and `C_x`, two unrelated
`Classical.choice` terms, so replacing one of them by its negative is again a valid choice (fpbc2's negation
argument); a sheaf-to-singular `H¹` comparison natural in homeomorphisms is needed instead.

Not claimed: `ActualStalkSingularChartIndependent`, flatness of G3′ (unit G4b), deck equivariance (unit G3b).
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem
open HodgeLean.Foundations.Library.HigherDirectImage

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

/-- **The model of the chart at `a` in singular cohomology, derived form**: `R¹Γ(C_a, j_*ℚ) ≃+ H¹(C_a; ℚ)`, through
F1's `sheafHIsoRightDerivedSections` at the model fibre `C_a` (the one choice of G3′ for this chart) and
`actualChartModelSingular a`. Source: The Stacks Project (2026 online edition), Tag 01DY (sheaf cohomology as right
derived functors of global sections; citation not checked against the text), through F1's
`ProperBaseChange.sheafHIsoRightDerivedSections`; Bredon, *Sheaf Theory*, 2nd ed. (GTM 170, 1997), §III.1 (citation
not checked against the text), through `actualChartModelSingular`. -/
def actualChartModelSingularDerived (a : boundary_punctured 17) :
    ToType (((Stacks.Topology.sectionsFunctor (TopCat.of (actualCompactFamily.chart a).Z)).rightDerived 1).obj
        (complementPushforward (actualCompactFamily.chart a).DZ (actualCompactFamily.chart a).𝒱Z)) ≃+
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C) 1 :=
  (ProperBaseChange.sheafHIsoRightDerivedSections (TopCat.of (actualCompactFamily.chart a).Z)
      (complementPushforward (actualCompactFamily.chart a).DZ (actualCompactFamily.chart a).𝒱Z)
      1).symm.addCommGroupIsoToAddEquiv.trans
    (actualChartModelSingular a)

/-- The choice-free part of G3′ through the chart at `a`: the stalk of `R¹a_*(j_*ℚ)` at `x ∈ V_a` is
`R¹Γ(C_a, j_*ℚ)`, by F1's derived proper base change at `x` and fpbc2's derived chart identification.
Source: The Stacks Project (2026 online edition), Tag 09V5 (F1's `ProperBaseChange.higherDirectImageStalkIso`;
checked against source in F1's port); Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1,
p. 7 (as cited in fpbc2's `chartFiberDerivedModelIso`). -/
def actualStalkDerivedChartIso (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V) :
    (Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) x).obj
        (parabolicHigherDirectImage actualCompactFamily 1) ≅
      ((Stacks.Topology.sectionsFunctor (TopCat.of (actualCompactFamily.chart a).Z)).rightDerived 1).obj
        (complementPushforward (actualCompactFamily.chart a).DZ (actualCompactFamily.chart a).𝒱Z) :=
  ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom actualCompactFamily.π) x
      actualCompactFamily.isProperMap.isClosedMap
      (actualCompactFamily.isProperMap.isCompact_preimage isCompact_singleton) actualCompactFamily.isSeparatedMap 1
      (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱) ≪≫
    ParabolicFibreDerived.ParabolicChartDerived.chartFiberDerivedModelIso (actualCompactFamily.chart a) x hx 1

/-- **G3′ through the chart at `a`.** For `x ∈ V_a`, the stalk `𝓡_x` is `H¹(C_x; ℚ)`: G3's stalk step, the
choice-free `actualStalkDerivedChartIso a x hx`, the model comparison `actualChartModelSingularDerived a` at `C_a`, and
the singular pullback along the fibre coordinate `C_x ≅ C_a` of the chart.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, TeX l.466-473 (the stalk of `R¹a_*K` at `b`
is `H¹(C_b; K)`; checked against source); `StalkSingular.stalkR1Equiv`, `actualStalkDerivedChartIso`,
`actualChartModelSingularDerived`, `StalkSingularChart.cohomologyMapEquiv`. -/
def actualStalkSingularDerivedAt (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V) :
    ToType ((𝓡).presheaf.stalk x) ≃+
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover x).C) 1 :=
  (StalkSingular.stalkR1Equiv x).trans
    ((actualStalkDerivedChartIso a x hx).addCommGroupIsoToAddEquiv.trans
      ((actualChartModelSingularDerived a).trans
        (StalkSingularChart.cohomologyMapEquiv (actualChartCoordinateIso a x hx) 1).toAddEquiv))

/-- **G3′**: the stalk comparison `𝓡_x ≃+ H¹(C_x; ℚ)` through the chart centred at `x`.
Source: `actualStalkSingularDerivedAt`; weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`,
TeX l.466-473 (checked against source). -/
def actualStalkSingularDerived (x : boundary_punctured 17) :
    ToType ((𝓡).presheaf.stalk x) ≃+
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover x).C) 1 :=
  actualStalkSingularDerivedAt x x (actualCompactFamily.chart x).mem

/-- **The named missing statement: chart independence of G3′.** For every chart centre `a` and `x ∈ V_a`, G3′ read
through the chart at `a` is G3′ read through the chart centred at `x`. Both sides share the choice-free part up to
the model fibre; they differ in the comparison `sheafHIsoRightDerivedSections` taken at `C_a` and at `C_x` (two
separate `Classical.choice` terms), moved to `C_x` by the two chart homeomorphisms. Source: Dettweiler–Wewers
(2004), arXiv:math/0310139v2, §2.1, proof of Lemma 2.2, p. 7 (the fibre identification does not depend on the
chart; citation not checked against the text). -/
def ActualStalkSingularChartIndependent : Prop :=
  ∀ (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V),
    actualStalkSingularDerivedAt a x hx = actualStalkSingularDerived x

set_option maxRecDepth 8000 in
/-- `actualStalkSingularDerivedAt` evaluated as the composite of its four steps.
Source: `actualStalkSingularDerivedAt` (definition); Mathlib `AddEquiv.trans_apply`. -/
theorem actualStalkSingularDerivedAt_apply (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V)
    (r : ToType ((𝓡).presheaf.stalk x)) :
    actualStalkSingularDerivedAt a x hx r =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom
        (actualChartModelSingularDerived a
          ((actualStalkDerivedChartIso a x hx).addCommGroupIsoToAddEquiv (StalkSingular.stalkR1Equiv x r))) :=
  (AddEquiv.trans_apply _ _ r).trans
    ((AddEquiv.trans_apply _ _ _).trans (AddEquiv.trans_apply _ _ _))

set_option maxRecDepth 8000 in
/-- fpbc2's `chartFiberEquivDerived` on the hinge, evaluated through `actualStalkDerivedChartIso`.
Source: `ParabolicFibreDerived.fiberEquivDerivedAt` (definition); Mathlib `AddEquiv.trans_apply`,
`CategoryTheory.comp_apply`. -/
theorem chartFiberEquivDerived_apply (H : LocallyConstantHigherDirectImage actualCompactFamily 1)
    (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V)
    (v : (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x) :
    ParabolicFibreDerived.chartFiberEquivDerived actualCompactFamily H a x hx v =
      (actualStalkDerivedChartIso a x hx).addCommGroupIsoToAddEquiv
        (((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) x).mapIso
          H.iso).addCommGroupIsoToAddEquiv (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x v)) :=
  (AddEquiv.trans_apply _ _ v).trans
    (CategoryTheory.comp_apply ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) x).mapIso
      H.iso).hom (actualStalkDerivedChartIso a x hx).hom (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x v))

set_option maxRecDepth 8000 in
/-- **Unit G4a, second statement, derived form, at a chart.** Let `H` be a rational form of `R¹a_*(j_*ℚ)`, `a` a chart
centre, `x ∈ V_a`, and `r ∈ 𝓡_x`, `v ∈ H_x` germs with the same image in the stalk of `R¹a_*(j_*ℚ)` (`hv`). Then G3′
through the chart at `a` sends `r` to the singular pullback along the fibre coordinate `C_x ≅ C_a` of
`actualChartModelSingularDerived a (chartFiberEquivDerived actualCompactFamily H a x hx v)`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, TeX l.466-473 (checked against source);
Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (as cited in fpbc2);
`actualStalkSingularDerivedAt_apply`, `chartFiberEquivDerived_apply`. -/
theorem actualStalkSingularDerivedAt_chartFiberEquivDerived
    (H : LocallyConstantHigherDirectImage actualCompactFamily 1)
    (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V) (r : ToType ((𝓡).presheaf.stalk x))
    (v : (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x)
    (hv : StalkSingular.stalkR1Equiv x r =
      ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) x).mapIso
        H.iso).addCommGroupIsoToAddEquiv (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x v)) :
    actualStalkSingularDerivedAt a x hx r =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom
        (actualChartModelSingularDerived a
          (ParabolicFibreDerived.chartFiberEquivDerived actualCompactFamily H a x hx v)) :=
  (actualStalkSingularDerivedAt_apply a x hx r).trans
    ((congrArg (fun t ↦ AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom
      (actualChartModelSingularDerived a ((actualStalkDerivedChartIso a x hx).addCommGroupIsoToAddEquiv t))) hv).trans
      (congrArg (fun t ↦ AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom
        (actualChartModelSingularDerived a t)) (chartFiberEquivDerived_apply H a x hx v).symm))

/-- **Unit G4a, second statement, derived form.** Given the chart independence of G3′
(`ActualStalkSingularChartIndependent`, the named missing statement), G3′ at `x ∈ V_a` sends `r` to the singular
pullback along the fibre coordinate `C_x ≅ C_a` of `actualChartModelSingularDerived a (chartFiberEquivDerived
actualCompactFamily H a x hx v)`, for matching germs `r`, `v`.
Source: `actualStalkSingularDerivedAt_chartFiberEquivDerived`, `ActualStalkSingularChartIndependent`; weil-qsqrt3 v1.5
(`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, TeX l.466-473 (checked against source). -/
theorem actualStalkSingularDerived_chartFiberEquivDerived (hci : ActualStalkSingularChartIndependent)
    (H : LocallyConstantHigherDirectImage actualCompactFamily 1)
    (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V) (r : ToType ((𝓡).presheaf.stalk x))
    (v : (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x)
    (hv : StalkSingular.stalkR1Equiv x r =
      ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) x).mapIso
        H.iso).addCommGroupIsoToAddEquiv (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x v)) :
    actualStalkSingularDerived x r =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom
        (actualChartModelSingularDerived a
          (ParabolicFibreDerived.chartFiberEquivDerived actualCompactFamily H a x hx v)) :=
  (congrArg (fun e ↦ e r) (hci a x hx)).symm.trans
    (actualStalkSingularDerivedAt_chartFiberEquivDerived H a x hx r v hv)

end HodgeLean.Foundations.Program.G34Native.LemGm
