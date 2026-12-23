module

public import HodgeLean.Foundations.Program.G34Native.Assembly.Top
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneAmendmentWitnessActual
/-! # Theorem A and the rank from the amended Φ binders (`AmendedTopBinders`)

The mechanical check that the Top amendment carries. `AmendedTopBinders`
(`PlaneAmendmentWitnessActual.lean`) is the amended Φ binder block at Top's constants. Here its
conjuncts are fed, one by one, to the amended Top and to the amended `g34_retained_periodMap_rank`,
with no `Iff.rfl` copy in between, so the elaborator checks every conjunct against the real binder
types of `Top.lean` and `PeriodMap.lean`.

* `g34_actual_theoremA_of_amendedBinders`: Top's telescope with the Φ block replaced by
  `h : AmendedTopBinders …` gives Theorem A.
* `g34_retained_periodMap_rank_of_amendedBinders`: the same conjuncts give full rank of
  `d period` at a point of `SlitPatch ∩ germ` (through the amended `_rank`).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

@[expose] public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits MvPolynomial Set
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Algebraic HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic
open HodgeLean.Adapters HodgeLean.Foundations.Analytic HodgeLean.Foundations.Singular
open scoped CategoryTheory.MonObj TensorProduct ContDiff Manifold BigOperators UpperHalfPlane
open Filter Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "E" => (Fin (4 ^ 2) → ℂ)
local notation "FixedPeriods" =>
  b2_constLocalSystem B (weil_period_Lattice (Fin 4 ⊕ Fin 4))
local macro "FixedMarkings" : term =>
  `(weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres)
local notation "FixedDual" => b2b_dualLocalSystem FixedPeriods
local macro "HPoly" n:term:arg I:term:arg P:term:arg : term =>
  `(∃ d₀ : ℕ, ∀ d ≥ d₀, (quotientHilbertFunction $n $I d : ℚ) = Polynomial.eval (d : ℚ) $P)

open MarkedReferencePrymEndpoint (boundaryAnchor index marked_reference_prym_based_match)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

local notation "Base" => (Fin 17 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "SlitWindow" => retainedSmoothingW
local notation "SlitPatch" => (marked_smoothing_domain SlitWindow : Set Base)
set_option hygiene false in
local notation "SlitData" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
set_option quotPrecheck false in
local notation "SlitL" => (SlitData).variation.L
local notation "SlitPeriods" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
set_option hygiene false in
local notation "hr" => slitPin.radius_eq
set_option hygiene false in
local notation "href" => slitPin.anchor_eq
set_option quotPrecheck false in
local notation "loop(" j ")" => Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (SlitData).reference) j)
set_option quotPrecheck false in
local notation "SlitReturn(" j ")" => (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j).toLinearMap
local notation "root" => hp_embed QuadraticAlgebra.omega
set_option quotPrecheck false in
local notation "LeftEig" => (marked_diagonal_operator SlitData).eigenspace root
local notation "SlitPowers" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
local notation "SlitLog(" j ")" => g34b_Mlog hp_embed 1 SlitPowers j
local notation "limitPlane" => e1_limitHodge (marked_diagonal_variation SlitData)
  (MarkedDiagonalIntegralDataOf.reference SlitData) 1
local notation "Geo" => markedPrintedGeometricPrymFamily

local notation "Block" => (Fin 4 → ℂ)
local macro "flattenGraph" f:term:arg : term =>
  `(fun i : Fin (4 ^ 2) ↦
    let ij := finProdFinEquiv.symm (Fin.cast (sq 4) i)
    (LinearMap.toMatrix' ($f : Block →L[ℂ] Block).toLinearMap) ij.1 ij.2)

namespace G34TopAmendedBinders

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Theorem A from the amended binders.** Top's telescope (`g34_actual_theoremA_of_premises`,
verbatim up to `hRelative`), Top's pins and bound data with the new `limitPeriod`, and
`h : AmendedTopBinders …` in place of Top's Φ binder block; the proof applies the amended
`g34_actual_theoremA_of_premises` to the conjuncts of `h` in signature order (`h.1`, `h.2.1`, …, the
inner `∃ hscale` unpacked). Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §9, Theorem A, and §8.2,
Proposition 8.5 with l.494, l.501, l.509, l.517. Assembly instrument: assumes the listed premises;
it is not evidence that they hold. -/
theorem g34_actual_theoremA_of_amendedBinders
    (L : d1_LocalSystem B)
    (mark : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ] L.fiber m)
    (degreeOneMark : ∀ m, HQ ((F).univ m).X 1 ≃ₗ[ℚ] (FixedDual).fiber m)
    (hDegreeOnePeriods : ∀ m (x : HQ ((F).univ m).X 1) (l : (FixedPeriods).fiber m),
      (show b2b_dual ((FixedPeriods).fiber m) from degreeOneMark m x) l =
        b63g4_periodEval ((F).univ m).X (FixedMarkings m l) x)
    (cohomologyMark : ∀ m, L.fiber m ≃ₗ[ℚ] (⋀[ℚ]^8 ((FixedDual).fiber m)))
    (hMark : ∀ m, (mark m).trans (cohomologyMark m) =
      (markedSpreadCupWedge m).trans (exteriorPowerEquiv (degreeOneMark m) 8))
    (hTransport : ∀ {m} (path : Path.Homotopic.Quotient m origin),
      (L.transport path).trans (cohomologyMark origin) =
        (cohomologyMark m).trans (exteriorPowerEquiv ((FixedDual).transport path) 8))
    (hflat : ∀ m (path : Path.Homotopic.Quotient m origin),
      (weilClassOf (finiteBetti_abelian ((F).univ m).X)
        (spec_bettiDeRhamIso_abelian ((F).univ m).X)
        (hodgeDecomposition_of_abelian ((F).univ m).X)
        (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W (((F).member m).polarized.isWeilType)).map
        ((mark m).trans (L.transport path)).toLinearMap =
      (weilClassOf (finiteBetti_abelian ((F).univ origin).X)
        (spec_bettiDeRhamIso_abelian ((F).univ origin).X)
        (hodgeDecomposition_of_abelian ((F).univ origin).X)
        (torusCohomology_cupProductOf ((F).univ origin).X) ((F).univ origin).W
        (((F).member origin).polarized.isWeilType)).map (mark origin).toLinearMap)
    (minimumDegree : ℕ → Polynomial ℚ → ℕ)
    (hGrowth : ∀ (n D k s : ℕ) (P : Polynomial ℚ),
      (∃ I : SaturatedIdeal n, HPoly n I.ideal P) → minimumDegree n P ≤ D →
      (k : ℚ) = P.eval (D : ℚ) → (s : ℚ) = P.eval ((D + 1 : ℕ) : ℚ) →
      (∀ I : SaturatedIdeal n, HPoly n I.ideal P →
        ∀ d ≥ D, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      ∀ K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D),
        Module.finrank ℂ (_ ⧸ K) = k →
        s ≤ Module.finrank ℂ (_ ⧸ nextDegreeProducts n D K) →
        ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧ equationSpace n I.ideal D = K)
    (M : Over (Spec ↧ℂ))
    [moduliFiniteType : LocallyOfFiniteType M.hom] [moduliQuasiCompact : QuasiCompact M.hom]
    [moduliSeparated : IsSeparated M.hom]
    (relativeA : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (hqOrbit : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B)
      (f4_analytification M) q)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (hilbertSpace : ∀ P : Polynomial ℚ, P.natDegree = 4 → Over M.left)
    (universalIdeal : ∀ P hP, (pullback relativeA.total.hom (hilbertSpace P hP).hom).IdealSheafData)
    (cycleIndex : Type) [cycleCountable : Countable cycleIndex]
    (cycleDim : cycleIndex → ℕ) (cycleSpace : cycleIndex → Type)
    [cycleTopology : ∀ i, TopologicalSpace (cycleSpace i)]
    [cycleT2 : ∀ i, T2Space (cycleSpace i)]
    [cycleCharts : ∀ i, ChartedSpace (Fin (cycleDim i) → ℂ) (cycleSpace i)]
    [cycleManifold : ∀ i, IsManifold 𝓘(ℂ, Fin (cycleDim i) → ℂ) ω (cycleSpace i)]
    (cycleProjection : ∀ i, cycleSpace i → B)
    (cycleClass : ∀ i, cycleSpace i → L.fiber origin)
    (wordLength : cycleIndex → ℕ)
    (hilbertPoly : ∀ i, Fin (wordLength i) → {P : Polynomial ℚ // P.natDegree = 4})
    (hilbertPoint : ∀ i (_p : cycleSpace i) (j : Fin (wordLength i)),
      Spec ↧ℂ ⟶ (hilbertSpace (hilbertPoly i j).val (hilbertPoly i j).property).left)
    (resolvedSource : cycleIndex → Over (Spec ↧ℂ)) (resolvedProjection : ∀ i, resolvedSource i ⟶ M)
    (resolvedPoint : ∀ i, cycleSpace i → ComplexPoint (resolvedSource i))
    (resolvedSlot : ∀ i j, (resolvedSource i).left ⟶ (hilbertSpace (hilbertPoly i j).val (hilbertPoly i j).property).left)
    (hResolvedOverOrbit : ∀ i p, Point.map (resolvedProjection i) (resolvedPoint i p) = q (cycleProjection i p))
    (hResolvedSlotOver : ∀ i j, resolvedSlot i j ≫ (hilbertSpace (hilbertPoly i j).val (hilbertPoly i j).property).hom =
      (resolvedProjection i).left)
    (hResolvedSlotPoint : ∀ i p j, (resolvedPoint i p).left ≫ resolvedSlot i j = hilbertPoint i p j)
    (goodIndex : Type) [goodCountable : Countable goodIndex]
    (goodSource : goodIndex → Over (Spec ↧ℂ)) (goodProjection : ∀ i, goodSource i ⟶ M)
    (goodWordIndex : goodIndex → cycleIndex)
    (goodToResolved : ∀ i, goodSource i ⟶ resolvedSource (goodWordIndex i))
    (hGoodProjection : ∀ i, goodToResolved i ≫ resolvedProjection (goodWordIndex i) = goodProjection i)
    (hGoodProper : ∀ i, IsProper (goodProjection i).left)
    (hGoodWordComparison : ∀ m : B, wtr_WeilAlg ((F).univ m) ↔
      ∃ i, ∃ p : ComplexPoint (goodSource i), Point.map (goodProjection i) p = q m)
    (hHilbertBase : ∀ i p j,
      hilbertPoint i p j ≫
        (hilbertSpace (hilbertPoly i j).val (hilbertPoly i j).property).hom =
          (q (cycleProjection i p)).left)
    (cycleIdeal : ∀ i (p : cycleSpace i), Fin (wordLength i) →
      ((F).univ (cycleProjection i p)).X.left.IdealSheafData)
    (hHilbertIdeal : ∀ i p j,
      let H := hilbertSpace (hilbertPoly i j).val (hilbertPoly i j).property
      let m := cycleProjection i p
      let a : pullback relativeA.total.hom (q m).left ⟶ pullback relativeA.total.hom H.hom :=
        pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ hilbertPoint i p j) (by
          rw [Category.assoc, hHilbertBase, pullback.condition])
      cycleIdeal i p j = (universalIdeal (hilbertPoly i j).val (hilbertPoly i j).property).comap
        ((fibreIso m).inv.left ≫ a))
    (hCycleProper : ∀ i, IsProperMap (cycleProjection i))
    (hCycleHolomorphic : ∀ i,
      ContMDiff 𝓘(ℂ, Fin (cycleDim i) → ℂ) 𝓘(ℂ, E) ω (cycleProjection i))
    (hCycleLocallyConstant : ∀ i, IsLocallyConstant (cycleClass i))
    (hCycleClass : ∀ (frame : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
        L.fiber origin),
      (∀ m (path : Path.Homotopic.Quotient m origin),
        frame m = (mark m).trans (L.transport path)) →
      ∀ i p, cycleClass i p = frame (cycleProjection i p)
        (∑ j : Fin (wordLength i),
          let A := (F).univ (cycleProjection i p)
          Top.restrictedHilbertClass A.X (f1_weilDegree A) (cycleIdeal i p j)))
    (hRelative : ∀ (frame : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
        L.fiber origin),
      (∀ m (path : Path.Homotopic.Quotient m origin),
        frame m = (mark m).trans (L.transport path)) →
      ∀ m v, v ∈ f1_fibreClasses (F).univ frame m →
        ∃ i, ∃ p : cycleSpace i, cycleProjection i p = m ∧ cycleClass i p = v)
    (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
    (seed : wtr_Domain 4) (retainedMark : G34RetainedPeriodPin.Marking seed)
    (period : Base → Period) (limitPeriod : Base → Period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base)
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (columns : Fin 17 → Base → Period)
    (e : Base → Period ≃ₗ[ℂ] Period)
    (h : G34PlaneWitnessActual.AmendedTopBinders slitPin curvePin appendixPin winding seed
      retainedMark period limitPeriod positiveMark principalPath germ chart ψ columns e)
    (X : Over (Spec ↧ℂ))
    [xGroup : GrpObj X] [xComm : IsCommMonObj X]
    [xIntegral : IsIntegral X.left] [xSmooth : Smooth X.hom]
    [xProjective : IsProjective X.hom] :
    G34TheoremAStatement X := by
  obtain ⟨hscale, hrest⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
  exact
  g34_actual_theoremA_of_premises L mark degreeOneMark hDegreeOnePeriods cohomologyMark hMark
    hTransport hflat minimumDegree hGrowth M relativeA q hqOrbit fibreIso hilbertSpace universalIdeal
    cycleIndex cycleDim cycleSpace cycleProjection cycleClass wordLength hilbertPoly hilbertPoint
    resolvedSource resolvedProjection resolvedPoint resolvedSlot hResolvedOverOrbit hResolvedSlotOver
    hResolvedSlotPoint goodIndex goodSource goodProjection goodWordIndex goodToResolved
    hGoodProjection hGoodProper hGoodWordComparison hHilbertBase cycleIdeal hHilbertIdeal
    hCycleProper hCycleHolomorphic hCycleLocallyConstant hCycleClass hRelative slitPin curvePin appendixPin winding
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 seed retainedMark h.2.2.2.2.1 h.2.2.2.2.2.1 period
      h.2.2.2.2.2.2.1 limitPeriod h.2.2.2.2.2.2.2.1 positiveMark principalPath germ
      h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 chart ψ
      h.2.2.2.2.2.2.2.2.2.2.2.1 hscale hrest.1 hrest.2.1 hrest.2.2.1 hrest.2.2.2.1 columns
      hrest.2.2.2.2.1 hrest.2.2.2.2.2.1 e hrest.2.2.2.2.2.2.1 hrest.2.2.2.2.2.2.2.1
      hrest.2.2.2.2.2.2.2.2 X

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Full rank from the amended binders.** The conjuncts of `h : AmendedTopBinders …` other
than `hCor47` (which `g34_retained_periodMap_rank` does not take) are fed to the amended
`g34_retained_periodMap_rank` in signature order: `d period` has rank `4 ^ 2` at a point of
`SlitPatch ∩ germ`. So the amended binders and full rank of `d period` hold together whenever the
amended binders hold (the BEFORE clash `phi_frame_model_clash` needs the BEFORE
`hperiod_compat_vhs`, which `AmendedTopBinders` does not contain).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, Proposition 8.5.

Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_retained_periodMap_rank_of_amendedBinders
    (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
    (seed : wtr_Domain 4) (retainedMark : G34RetainedPeriodPin.Marking seed)
    (period : Base → Period) (limitPeriod : Base → Period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base)
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (columns : Fin 17 → Base → Period)
    (e : Base → Period ≃ₗ[ℂ] Period)
    (h : G34PlaneWitnessActual.AmendedTopBinders slitPin curvePin appendixPin winding seed
      retainedMark period limitPeriod positiveMark principalPath germ chart ψ columns e) :
    ∃ t ∈ SlitPatch ∩ (germ : Set Base),
      Module.finrank ℂ (LinearMap.range (fderiv ℂ period t : Base →ₗ[ℂ] Period)) = 4 ^ 2 := by
  obtain ⟨hscale, hrest⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
  exact g34_retained_periodMap_rank slitPin curvePin appendixPin winding
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 seed retainedMark h.2.2.2.2.1 h.2.2.2.2.2.1 period
    h.2.2.2.2.2.2.1 limitPeriod h.2.2.2.2.2.2.2.1 positiveMark principalPath germ
    h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 chart ψ h.2.2.2.2.2.2.2.2.2.2.2.1 hscale
    hrest.1 hrest.2.1 hrest.2.2.1 hrest.2.2.2.1 columns hrest.2.2.2.2.1 hrest.2.2.2.2.2.1 e
    hrest.2.2.2.2.2.2.1 hrest.2.2.2.2.2.2.2.1 hrest.2.2.2.2.2.2.2.2

#print axioms g34_actual_theoremA_of_amendedBinders
#print axioms g34_retained_periodMap_rank_of_amendedBinders

end G34TopAmendedBinders

end HodgeLean.Foundations.Program.G34Native
