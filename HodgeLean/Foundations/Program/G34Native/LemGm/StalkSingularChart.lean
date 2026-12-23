module

public import HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingular
public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFibreBaseChangeEmpty

@[expose] public section

/-!
# Chart moves read through the stalk comparison

PAPER: weil-qsqrt3-v1.5.tex, §8.1, Lemma `lem:gm`, l.466-473 (the stalk of `R¹a_*K` at `b` is `H¹(C_b; K)`; the paper
reads `R¹a_*K` as a local system without argument, proof l.472). `ParabolicFibreBaseChange.chartFiberEquiv` at a chart
`a` re-centred at `x` is the chart-free identification composed with the `H¹` map of the fibre coordinate of the chart
at `x`. Standard sources: Dettweiler–Wewers, arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization
identifies the fibres; as cited in C11); Bredon, *Sheaf Theory*, 2nd ed. (GTM 170, 1997), §III.1 (citation not checked
against the text, through unit C18 and its naturality).

For `F = printedCommonWindowFamily actualCover actualMonodromy`, the hinge `actualCompactFamily` (unit G1, charts from
`local_product`), a chart centre `a` and a point `x` of the chart's neighbourhood `V_a`:

* `actualChartCoordinateIso a x hx : C_x ≅ C_a`: the fibre homeomorphism `(F).fibre x : C_x ≃ₜ a⁻¹(x)` (unit G3)
  followed by the fibre coordinate of the chart at `a` re-centred at `x` (C11's `fiberIso`);
* `actualChartModelSingular a`: the model `H¹(C_a, j_*ℚ)` of the chart at `a` is singular `H¹(C_a; ℚ)` (unit G0's
  `j_*ℚ ≅ ℚ` and unit C18);
* `StalkSingularChart.fibreSheafHEquiv_eq_chart` (the fibre step): G3's fibre step `H¹(a⁻¹(x), ℚ) ≃+ H¹(C_x; ℚ)` is the
  `H¹` map of `actualChartCoordinateIso a x hx` applied to C11's fibre step of the re-centred chart, read in singular
  cohomology. Choice-free on both sides (the generic statement
  `ParabolicFibreBaseChangeEmpty.fiberRestrictionSheafHEquiv_constants` and C18's naturality);
* `actualStalkSingular_chartFiberEquiv` (**the second statement of G4a**): for a rational form `H` of `R¹a_*(j_*ℚ)`
  and matching germs `r ∈ 𝓡_x`, `v ∈ H_x`, unit G3's comparison `actualStalkSingular x r` is the `H¹` map of the fibre
  coordinate applied to `chartFiberEquiv actualCompactFamily H a x hx v`. Both sides pass through F1's
  `higherDirectImageStalkIsoSheafH` at `x`, with the same argument, so its per-fibre choice cancels.

DECIDED: the statement reads G3's comparison as the image of `chartFiberEquiv` (`actualStalkSingular x r =
cohomologyMap (C_x → C_a) (model (chartFiberEquiv … v))`), the direction G4b consumes (a locally constant identified germ
gives `actualStalkSingular` at every point of the chart through one fixed class), with no inverse map.

Not claimed: local constancy of `chartFiberEquiv` or of `actualStalkSingular` along the base (unit F-PBC, unit G4b), the
first statement of G4a, or any statement on deck equivariance (unit G3b).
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

namespace StalkSingularChart

/-- The base `B = (Δ*)¹⁷` is locally path-connected (an open subset of `ℂ¹⁷`).
Source: Mathlib `IsOpen.locallyPathConnectedSpace`; `boundary_punctured` (an open set). -/
theorem base_locallyPathConnectedSpace : LocallyPathConnectedSpace (boundary_punctured 17) :=
  (boundary_punctured 17).isOpen.locallyPathConnectedSpace

/-- Singular cohomology pullback along an isomorphism of spaces `e : X ≅ Y`, as a linear equivalence
`H^n(Y; ℚ) ≃ₗ[ℚ] H^n(X; ℚ)` (inverse: the pullback along `e.inv`).
Source: HodgeConjecture `AlgebraicTopology.Singular.cohomologyMap_comp`, `cohomologyMap_id` (functoriality). -/
def cohomologyMapEquiv {X Y : TopCat.{0}} (e : X ≅ Y) (n : ℕ) :
    AlgebraicTopology.Singular.Cohomology ℚ Y n ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ X n :=
  LinearEquiv.ofLinear (AlgebraicTopology.Singular.cohomologyMap ℚ n e.hom)
    (AlgebraicTopology.Singular.cohomologyMap ℚ n e.inv)
    (by rw [← AlgebraicTopology.Singular.cohomologyMap_comp, e.hom_inv_id,
      AlgebraicTopology.Singular.cohomologyMap_id])
    (by rw [← AlgebraicTopology.Singular.cohomologyMap_comp, e.inv_hom_id,
      AlgebraicTopology.Singular.cohomologyMap_id])

/-- `cohomologyMapEquiv e n` evaluated: the singular pullback along `e.hom`.
Source: `cohomologyMapEquiv` (definition). -/
theorem cohomologyMapEquiv_apply {X Y : TopCat.{0}} (e : X ≅ Y) (n : ℕ)
    (c : AlgebraicTopology.Singular.Cohomology ℚ Y n) :
    cohomologyMapEquiv e n c = AlgebraicTopology.Singular.cohomologyMap ℚ n e.hom c :=
  rfl

end StalkSingularChart

attribute [local instance] StalkSingularChart.base_locallyPathConnectedSpace

/-- **The fibre coordinate of the chart at `a`, read at `x`**, as a homeomorphism of curves `C_x ≅ C_a`: the fibre
homeomorphism `(F).fibre x : C_x ≃ₜ a⁻¹(x)` (unit G3's `StalkSingular.fibreIso`) followed by the fibre coordinate
`a⁻¹(x) ≅ Z_a = C_a` of the chart at `a` re-centred at `x` (C11's `ParabolicChart.fiberIso`).
Source: `TopologicalCoverFamily.fibre` and `local_product` of `printedCommonWindowFamily` (main);
`StalkSingular.fibreIso`, `ParabolicChart.fiberIso`, `ParabolicChart.recenter`. -/
def actualChartCoordinateIso (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V) :
    TopCat.of (MarkedFullBaseGlobalSheet.centreCover x).C ≅ TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C :=
  StalkSingular.fibreIso x ≪≫ ((actualCompactFamily.chart a).recenter x hx).fiberIso

/-- The fibre coordinate evaluated: a point `z` of `C_x` goes to the curve coordinate of its image `(F).fibre x z` in
the product chart at `a`.
Source: `actualChartCoordinateIso`, `EmptyDivisor.LocalProduct.homeomorph`, `ParabolicChart.fiberIso_hom_apply`
(definitions). -/
theorem actualChartCoordinateIso_hom_apply (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V)
    (z : (MarkedFullBaseGlobalSheet.centreCover x).C) :
    (actualChartCoordinateIso a x hx).hom z = ((actualLocalProduct a).e ((F).fibre x z : (F).Total)).2 :=
  rfl

/-- **The model of the chart at `a` in singular cohomology.** The model fibre of `actualCompactFamily.chart a` is the
curve `C_a` with empty divisor and constant system `ℚ`, and `H¹(C_a, j_*ℚ)` is singular `H¹(C_a; ℚ)`: unit G0's
`j_*ℚ ≅ ℚ`, then unit C18.
Source: Bredon, *Sheaf Theory*, 2nd ed. (GTM 170, 1997), §III.1 (citation not checked against the text), through
`SheafSingular.sheafH_constant_equiv_singular`; `ParabolicFibreBaseChangeEmpty.emptyConstantsIso`. -/
def actualChartModelSingular (a : boundary_punctured 17) :
    Sheaf.H.{0} (complementPushforward (actualCompactFamily.chart a).DZ (actualCompactFamily.chart a).𝒱Z) 1 ≃+
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C) 1 :=
  letI := HodgeLean.Topology.RationalSheafComparison.cohomologyModule
    (TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C) 1
  (AddEquiv.ofBijective
      (Sheaf.H.map (ParabolicFibreBaseChangeEmpty.emptyConstantsIso
        (MarkedFullBaseGlobalSheet.centreCover a).C).hom 1)
      (HomeomorphCohomology.H_map_bijective_of_iso _ 1)).trans
    (HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := ℂ)
      (TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C) 1).toAddEquiv

namespace StalkSingularChart

/-- **The constant-coefficient fibre step in singular cohomology, generic.** For homeomorphisms `κ : X ≅ T` and
`e : T ≅ Z` of spaces, with `X` and `Z` manifolds, and a class `w ∈ H^n(T, ℚ)`: reading `w` on `X` through `κ`
(`sheafHEquivOfPullbackIso`, inverse) and then in singular cohomology is the singular pullback along `κ ≫ e` of `w`
read on `Z` through `e` and then in singular cohomology. Choice-free.
Source: `ParabolicFibreBaseChangeEmpty.sheafHEquivOfPullbackIso_constants_symm`,
`ParabolicFibreBaseChangeEmpty.constantCohomologyPullback_sheafHEquivOfPullbackIso`; F1's
`constantCohomologyPullback_comp`; `SheafSingular.sheafH_constant_equiv_singular_naturality` (unit C18; Bredon,
*Sheaf Theory*, 2nd ed. (GTM 170, 1997), §III.1, citation not checked against the text). -/
theorem sheafHEquivOfPullbackIso_constants_singular {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {X T Z : TopCat.{0}} [ChartedSpace E X] [SigmaCompactSpace X] [T2Space X] [ChartedSpace E' Z]
    [SigmaCompactSpace Z] [T2Space Z] (κ : X ≅ T) (e : T ≅ Z) (n : ℕ)
    (w : Sheaf.H.{0} (HodgeLean.Topology.RationalSheafComparison.constants T) n) :
    HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := E) X n
        ((HomeomorphCohomology.sheafHEquivOfPullbackIso κ (HodgeLean.Topology.RationalSheafComparison.constants T) (HodgeLean.Topology.RationalSheafComparison.constants X)
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso κ.hom (AddCommGrpCat.of ℚ)) n).symm w) =
      AlgebraicTopology.Singular.cohomologyMap ℚ n (κ.hom ≫ e.hom)
        (HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := E') Z n
          (HomeomorphCohomology.sheafHEquivOfPullbackIso e (HodgeLean.Topology.RationalSheafComparison.constants Z) (HodgeLean.Topology.RationalSheafComparison.constants T)
            (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.hom (AddCommGrpCat.of ℚ)) n w)) := by
  let z := HomeomorphCohomology.sheafHEquivOfPullbackIso e (HodgeLean.Topology.RationalSheafComparison.constants Z) (HodgeLean.Topology.RationalSheafComparison.constants T)
    (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.hom (AddCommGrpCat.of ℚ)) n w
  calc HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := E) X n
        ((HomeomorphCohomology.sheafHEquivOfPullbackIso κ (HodgeLean.Topology.RationalSheafComparison.constants T) (HodgeLean.Topology.RationalSheafComparison.constants X)
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso κ.hom (AddCommGrpCat.of ℚ)) n).symm w)
      = HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := E) X n
          (TopCat.SheafCohomology.constantCohomologyPullback κ.hom (AddCommGrpCat.of ℚ) n w) :=
        congrArg (fun t ↦ HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := E) X n t)
          (ParabolicFibreBaseChangeEmpty.sheafHEquivOfPullbackIso_constants_symm κ n w)
    _ = HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := E) X n
          (TopCat.SheafCohomology.constantCohomologyPullback κ.hom (AddCommGrpCat.of ℚ) n
            (TopCat.SheafCohomology.constantCohomologyPullback e.hom (AddCommGrpCat.of ℚ) n z)) :=
        congrArg (fun t ↦ HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := E) X n
          (TopCat.SheafCohomology.constantCohomologyPullback κ.hom (AddCommGrpCat.of ℚ) n t))
          (ParabolicFibreBaseChangeEmpty.constantCohomologyPullback_sheafHEquivOfPullbackIso e n w).symm
    _ = HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := E) X n
          (TopCat.SheafCohomology.constantCohomologyPullback (κ.hom ≫ e.hom) (AddCommGrpCat.of ℚ) n z) :=
        congrArg (fun t ↦ HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := E) X n t)
          (TopCat.SheafCohomology.constantCohomologyPullback_comp e.hom κ.hom (AddCommGrpCat.of ℚ) n z).symm
    _ = AlgebraicTopology.Singular.cohomologyMap ℚ n (κ.hom ≫ e.hom) (HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := E') Z n z) :=
        HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular_naturality X Z (κ.hom ≫ e.hom) n z

/-- Unit G3's fibre step evaluated: `fibreSheafHEquiv b u` is `u` restricted to constants on `a⁻¹(b)`, read on `C_b`
through the fibre homeomorphism, then in singular cohomology.
Source: `StalkSingular.fibreSheafHEquiv` (definition); Mathlib `AddEquiv.trans_apply`. -/
theorem fibreSheafHEquiv_apply (b : boundary_punctured 17)
    (u : Sheaf.H.{0} ((Stacks.Topology.restrictionFunctor (TopCat.of actualCompactFamily.X)
      (StalkSingular.actualFibre b)).obj (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱)) 1) :
    StalkSingular.fibreSheafHEquiv b u =
      HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := ℂ) (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1
        ((StalkSingular.curveFibreH1Equiv b).symm (Sheaf.H.map (StalkSingular.fibreConstantsIso b).hom 1 u)) :=
  (AddEquiv.trans_apply _ _ u).trans (AddEquiv.trans_apply _ _ _)

/-- `actualChartModelSingular a` evaluated.
Source: `actualChartModelSingular` (definition); Mathlib `AddEquiv.trans_apply`. -/
theorem actualChartModelSingular_apply (a : boundary_punctured 17)
    (y : Sheaf.H.{0} (complementPushforward (actualCompactFamily.chart a).DZ (actualCompactFamily.chart a).𝒱Z) 1) :
    actualChartModelSingular a y =
      HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := ℂ) (TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C) 1
        (Sheaf.H.map (ParabolicFibreBaseChangeEmpty.emptyConstantsIso (MarkedFullBaseGlobalSheet.centreCover a).C).hom
          1 y) :=
  AddEquiv.trans_apply _ _ y

/-- C11's fibre step of the chart at `a` re-centred at `x`, read on constants: the generic
`ParabolicFibreBaseChangeEmpty.fiberRestrictionSheafHEquiv_constants` at the product chart `actualLocalProduct a`, with
unit G3's `fibreConstantsIso`.
Source: `ParabolicFibreBaseChangeEmpty.fiberRestrictionSheafHEquiv_constants`; `StalkSingular.fibreConstantsIso`. -/
theorem fiberRestrictionSheafHEquiv_actual (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V)
    (u : Sheaf.H.{0} ((Stacks.Topology.restrictionFunctor (TopCat.of actualCompactFamily.X)
      (StalkSingular.actualFibre x)).obj (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱)) 1) :
    Sheaf.H.map (ParabolicFibreBaseChangeEmpty.emptyConstantsIso (MarkedFullBaseGlobalSheet.centreCover a).C).hom 1
        (((actualCompactFamily.chart a).recenter x hx).fiberRestrictionSheafHEquiv 1 u) =
      HomeomorphCohomology.sheafHEquivOfPullbackIso ((actualCompactFamily.chart a).recenter x hx).fiberIso
        (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C))
        (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of ↥(StalkSingular.actualFibre x)))
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso ((actualCompactFamily.chart a).recenter x hx).fiberIso.hom
          (AddCommGrpCat.of ℚ)) 1
        (Sheaf.H.map (StalkSingular.fibreConstantsIso x).hom 1 u) :=
  haveI := CompactParabolicBridge.total_locallyPathConnectedSpace
  ParabolicFibreBaseChangeEmpty.fiberRestrictionSheafHEquiv_constants (actualLocalProduct a) x hx 1 u

/-- **The fibre step through a chart.** For `x` in the neighbourhood of the chart at `a`, unit G3's fibre step
`H¹(a⁻¹(x), j_*ℚ) ≃+ H¹(C_x; ℚ)` is the `H¹` map of the fibre coordinate `C_x ≅ C_a` applied to C11's fibre step of
the chart at `a` re-centred at `x`, read in singular cohomology through `actualChartModelSingular a`. Choice-free:
C11's fibre step is the constant-coefficient pullback along the chart (`fiberRestrictionSheafHEquiv_actual`), and C18
is natural (`sheafHEquivOfPullbackIso_constants_singular`).
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization identifies
the fibres; as cited in C11); `fibreSheafHEquiv_apply`, `sheafHEquivOfPullbackIso_constants_singular`,
`actualChartModelSingular_apply`, `fiberRestrictionSheafHEquiv_actual`. -/
theorem fibreSheafHEquiv_eq_chart (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V)
    (u : Sheaf.H.{0} ((Stacks.Topology.restrictionFunctor (TopCat.of actualCompactFamily.X)
      (StalkSingular.actualFibre x)).obj (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱)) 1) :
    StalkSingular.fibreSheafHEquiv x u =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom
        (actualChartModelSingular a (((actualCompactFamily.chart a).recenter x hx).fiberRestrictionSheafHEquiv 1 u)) :=
  (fibreSheafHEquiv_apply x u).trans
    ((sheafHEquivOfPullbackIso_constants_singular (E := ℂ) (E' := ℂ)
      (X := TopCat.of (MarkedFullBaseGlobalSheet.centreCover x).C)
      (Z := TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C) (StalkSingular.fibreIso x)
      ((actualCompactFamily.chart a).recenter x hx).fiberIso 1
      (Sheaf.H.map (StalkSingular.fibreConstantsIso x).hom 1 u)).trans
      (congrArg (fun t ↦ AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom t)
        ((actualChartModelSingular_apply a _).trans
          (congrArg (fun t ↦ HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := ℂ) (TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C) 1 t)
            (fiberRestrictionSheafHEquiv_actual a x hx u))).symm))

/-- Main's `chartFiberEquiv` on the hinge, evaluated: the stalk of `H.iso`, unit G3's proper base change step, and
C11's fibre step of the chart at `a` re-centred at `x`.
Source: `ParabolicFibreBaseChange.fiberEquiv` (definition); `StalkSingular.properBaseChangeEquiv` (definition);
Mathlib `AddEquiv.trans_apply`, `CategoryTheory.comp_apply`. -/
theorem chartFiberEquiv_apply (H : LocallyConstantHigherDirectImage actualCompactFamily 1)
    (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V)
    (v : (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x) :
    ParabolicFibreBaseChange.chartFiberEquiv actualCompactFamily H a x hx v =
      ((actualCompactFamily.chart a).recenter x hx).fiberRestrictionSheafHEquiv 1
        (StalkSingular.properBaseChangeEquiv x
          (((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) x).mapIso
            H.iso).addCommGroupIsoToAddEquiv (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x v))) :=
  (AddEquiv.trans_apply _ _ v).trans
    ((AddEquiv.trans_apply _ _ _).trans
      (congrArg (fun t ↦ ((actualCompactFamily.chart a).recenter x hx).fiberRestrictionSheafHEquiv 1 t)
        (CategoryTheory.comp_apply
          ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) x).mapIso H.iso).hom
          (ProperBaseChange.higherDirectImageStalkIsoSheafH (f := TopCat.ofHom actualCompactFamily.π)
            actualCompactFamily.isProperMap actualCompactFamily.isSeparatedMap x 1
            (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱)).hom
          (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x v))))

end StalkSingularChart

/-- **Unit G4a, second statement: `chartFiberEquiv` read through unit G3's stalk comparison.** Let `H` be a rational
form of `R¹a_*(j_*ℚ)` of the hinge, `a` a chart centre, `x` a point of the chart's neighbourhood `V_a`, and `r ∈ 𝓡_x`,
`v ∈ H_x` germs with the same image in the stalk of `R¹a_*(j_*ℚ)` (`hv`). Then unit G3's comparison
`actualStalkSingular x r ∈ H¹(C_x; ℚ)` is the `H¹` map of the fibre coordinate `C_x ≅ C_a` of the chart at `a` applied
to `chartFiberEquiv actualCompactFamily H a x hx v ∈ H¹(C_a, j_*ℚ)`, read in singular cohomology. Both sides pass through
F1's proper base change at `x` with the same argument; the rest is the choice-free fibre step
`StalkSingularChart.fibreSheafHEquiv_eq_chart`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, TeX l.466-473 (the stalk of `R¹a_*K` at `b` is
`H¹(C_b; K)`; checked against source); Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1,
p. 7 (the trivialization identifies the fibres; as cited in C11); `actualStalkSingular_apply`,
`StalkSingularChart.fibreSheafHEquiv_eq_chart`. -/
theorem actualStalkSingular_chartFiberEquiv (H : LocallyConstantHigherDirectImage actualCompactFamily 1)
    (a x : boundary_punctured 17) (hx : x ∈ (actualCompactFamily.chart a).V) (r : ToType ((𝓡).presheaf.stalk x))
    (v : (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x)
    (hv : StalkSingular.stalkR1Equiv x r =
      ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) x).mapIso
        H.iso).addCommGroupIsoToAddEquiv (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x v)) :
    actualStalkSingular x r =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom
        (actualChartModelSingular a (ParabolicFibreBaseChange.chartFiberEquiv actualCompactFamily H a x hx v)) :=
  (actualStalkSingular_apply x r).trans
    ((congrArg (fun t ↦ StalkSingular.fibreSheafHEquiv x (StalkSingular.properBaseChangeEquiv x t)) hv).trans
      ((StalkSingularChart.fibreSheafHEquiv_eq_chart a x hx _).trans
        (congrArg (fun t ↦ AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a x hx).hom
          (actualChartModelSingular a t)) (StalkSingularChart.chartFiberEquiv_apply H a x hx v).symm)))

end HodgeLean.Foundations.Program.G34Native.LemGm
