module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PeriodMap
public import HodgeLean.Foundations.Program.G34Native.MarkedSpreadAssembly
public import HodgeLean.Foundations.Program.G34Native.MarkedParabolicProducer
public import HodgeLean.Foundations.Program.G34Endpoint
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreCycle
public import Other.AlgebraicGeometry.Cycle.ClassOnCycles
public import HodgeLean.Adapters.AbelianPower
public import HodgeLean.Foundations.Program.G34Native.MarkedActualSlitVHS
public import HodgeLean.Foundations.Program.G34Native.MarkedLeftFrameRange
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedLogarithms
public import HodgeLean.Foundations.Program.G34Native.MarkedSpreadBettiDefs
public import HodgeLean.Foundations.Program.WeilClassTransportDefs
import HodgeLean.Adapters.KleimanProduct
/-! # G34 top assembly

Implication from the retained boundary and spreading data.
Implication from the retained period germ, selected-fibre algebraicity and same-family Hilbert incidence.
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

local macro "retainedGraphTransition" u:term:arg : term =>
  `(fun z : Period ↦ flattenGraph (boundary_graphTransition
    (MarkedFullSlitMarking.printedUntwist 1 SlitPowers $u).toContinuousLinearMap
    (Matrix.toLin' (wtr_toMat 4 z)).toContinuousLinearMap))

local macro "retainedGraphMotion" j:term:arg z:term:arg : term =>
  `(fun a : ℂ ↦ flattenGraph (boundary_graphTransition
    ((ContinuousLinearMap.id ℂ (Block × Block)) +
      a • ((marked_root_limit_chart true).toLinearMap ∘ₗ Matrix.toLin' (g34b_Mlog hp_embed 1 SlitPowers $j) ∘ₗ
        (marked_root_limit_chart true).symm.toLinearMap).toContinuousLinearMap)
    (Matrix.toLin' (wtr_toMat 4 $z)).toContinuousLinearMap))

-- The `Mblock j`: the upper-right
-- block `fst ∘ chartL ∘ toLin' M(j) ∘ chartL⁻¹ ∘ inr` of the printed logarithm.
local macro "Mblock(" j:term ")" : term =>
  `(LinearMap.toContinuousLinearMap ((LinearMap.fst ℂ Block Block) ∘ₗ
    (marked_root_limit_chart true).toLinearMap ∘ₗ
      Matrix.toLin' (g34b_Mlog hp_embed 1 (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) $j) ∘ₗ
    (marked_root_limit_chart true).symm.toLinearMap ∘ₗ LinearMap.inr ℂ Block Block))

set_option maxHeartbeats 400000 in
/-- The Prym fibre at the retained selector has split discriminant.
Implication from the actual parabolic polarization at the selected fibre.
Source: G34 v1.5, §8.2, Proposition 8.5 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_retained_selected_fibre_disc
    (u : Fin 17 → ℂ) (hu : u ∈ marked_smoothing_domain retainedSmoothingW) :
    wtr_disc (g34h_fiber_polarized Prym (retainedSmoothingSelector ⟨u, hu⟩)) = 1 :=
  g34b_fiber_disc (Prym).fiber (g34h_fiber_polarized Prym)
    marked_geometric_parabolic_polarization (retainedSmoothingSelector ⟨u, hu⟩)

namespace Top

set_option maxHeartbeats 400000 in
/-- The cohomology class of the retained codimension part of a restricted Hilbert fibre.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
@[expose] def restrictedHilbertClass (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsNoetherian X.left] (d : ℕ) (J : X.left.IdealSheafData) :
    HQ X (2 * d) :=
  cycleClassOnCyclesOfComponents (fun x hx ↦ cycleComponentSheafClass X x hx)
    (codimensionFundamentalCycle J d)

/-- Nonzero transported class of a finite word of restricted Hilbert slots.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: actual-family nonvacuity is not checked; only the model case. -/
def NonzeroTransportedHilbertWord (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] [IsNoetherian X.left]
    (d : ℕ) {V : Type} [AddCommGroup V] [Module ℚ V]
    (frame : HQ X (2 * d) ≃ₗ[ℚ] V) (n : ℕ)
    (slots : Fin n → X.left.IdealSheafData) : Prop :=
  frame (∑ j, restrictedHilbertClass X d (slots j)) ≠ 0

/-- Good-source points inherit the resolved Hilbert word over the same moduli point.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed comparisons. -/
theorem goodWord_slot_over {G R M H : Over (Spec ↧ℂ)}
    (g : G ⟶ R) (r : R ⟶ M) (f : G ⟶ M) (slot : R.left ⟶ H.left)
    (base : H.left ⟶ M.left) (hf : g ≫ r = f) (hs : slot ≫ base = r.left)
    (p : ComplexPoint G) :
    (p.left ≫ g.left ≫ slot) ≫ base = (Point.map f p).left := by
  rw [Category.assoc, Category.assoc, hs]
  change p.left ≫ (g ≫ r).left = p.left ≫ f.left
  rw [hf]

/-- Over a common moduli point, the good source's restricted word has the transported
class of its resolved slots. The same restriction operation is used on both sides.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes that the good-point slots agree with the resolved slots. -/
theorem goodWord_transport_eq {G R : Over (Spec ↧ℂ)}
    (g : G ⟶ R) (p : ComplexPoint G)
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [IsNoetherian X.left]
    (d n : ℕ) {V : Type} [AddCommGroup V] [Module ℚ V]
    (frame : HQ X (2 * d) ≃ₗ[ℚ] V)
    (H : Fin n → Scheme) (slot : ∀ j, R.left ⟶ H j)
    (resolved : ∀ j, Spec ↧ℂ ⟶ H j)
    (restrict : ∀ j, (Spec ↧ℂ ⟶ H j) → X.left.IdealSheafData)
    (hslot : ∀ j, p.left ≫ g.left ≫ slot j = resolved j) :
    frame (∑ j, restrictedHilbertClass X d (restrict j (p.left ≫ g.left ≫ slot j))) =
      frame (∑ j, restrictedHilbertClass X d (restrict j (resolved j))) := by
  simp only [hslot]

end Top

set_option maxHeartbeats 400000 in
/-- Implication from nonnegative coefficients on a variable scheme.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
private theorem effective_cycle_class_of_nonnegative (X : Scheme.{0}) [CompactSpace X]
    (d : ℕ) {V : Type} [AddCommGroup V] (component : ∀ x : X, Order.coheight x = d → V)
    (cycle : codimensionCycleSubgroup X d) (heffective : ∀ x, 0 ≤ cycle x) :
    cycleClassOnCyclesOfComponents component cycle ∈ AddSubmonoid.closure
      {c | ∃ (x : X) (hx : Order.coheight x = d), c = component x hx} := by
  classical
  let coefficients := compactCycleToFinsupp cycle.val
  let generators : Set V := {c | ∃ (x : X) (hx : Order.coheight x = d), c = component x hx}
  change Finsupp.linearCombination ℤ
    (fun x ↦ if hx : Order.coheight x = d then component x hx else 0) coefficients ∈
      AddSubmonoid.closure generators
  rw [Finsupp.linearCombination_apply]
  refine sum_mem fun x hx ↦ ?_
  have hcodim : Order.coheight x = d := cycle.property x (Finsupp.mem_support_iff.mp hx)
  have hgenerator : component x hcodim ∈ AddSubmonoid.closure generators :=
    AddSubmonoid.subset_closure ⟨x, hcodim, rfl⟩
  have hnonneg : 0 ≤ coefficients x := heffective x
  change coefficients x • (if hx : Order.coheight x = d then component x hx else 0) ∈
    AddSubmonoid.closure generators
  rw [dif_pos hcodim]
  have hsmul : coefficients x • component x hcodim = (coefficients x).toNat • component x hcodim :=
    (congrArg (fun n : ℤ ↦ n • component x hcodim)
      (Int.toNat_of_nonneg hnonneg)).symm.trans (natCast_zsmul _ _)
  rw [hsmul]
  exact nsmul_mem hgenerator _

set_option maxHeartbeats 400000 in
/-- Implication from the nonnegative local lengths of a restricted Hilbert fibre.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
private theorem restricted_cycle_class_effective (A : g32t_Sixfold) [IsNoetherian A.X.left]
    (J : A.X.left.IdealSheafData) :
    Top.restrictedHilbertClass A.X (f1_weilDegree A) J ∈ f1_effectiveClasses A (f1_weilDegree A) :=
  effective_cycle_class_of_nonnegative A.X.left (f1_weilDegree A)
    (fun x hx ↦ cycleComponentSheafClass A.X x hx)
    (codimensionFundamentalCycle J (f1_weilDegree A))
    (codimensionFundamentalCycle_coefficients J (f1_weilDegree A)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Theorem A, assembly from explicit premises. Implication from the retained period germ, the Corollary 4.7 input and
same-family Hilbert incidence. Source: G34 v1.5, §9, Theorem A and Lemma 9.1 (checked against source). Assembly
instrument: assumes the listed premises; it is not evidence that they hold. Actual-family nonvacuity is not checked;
only the model case. Joint realizability of the premises at one instance is not shown; the pins are realized separately
in Assembly.ActualPins. -/
theorem g34_actual_theoremA_of_premises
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
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j x) =
      (b2b_dualLocalSystem SlitPeriods).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor SlitData hr href lift).val (atAnchor SlitData hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((SlitPeriods).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (SlitReturn(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' SlitLog(j)))
    (seed : wtr_Domain 4)
    (retainedMark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction retainedMark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization retainedMark)
    (period : Base → Period)
    (mapsTo : MapsTo period SlitPatch (wtr_Domain 4 : Set Period))
    (limitPeriod : Base → Period)
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration retainedMark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (hCor47 : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      wtr_WeilAlg ((Prym).fiber (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (han : AnalyticOnNhd ℂ period (SlitPatch ∩ (germ : Set Base)))
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (hψ : AnalyticAt ℂ ψ 0)
    (hscale : ∀ u ∈ SlitPatch ∩ (germ : Set Base), (fun j ↦ u j / ((SlitData).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint SlitData b hb))
    (hperiod_compat_vhs : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint SlitData b hb)) →
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (SlitData).variation (fun _ ↦ (SlitData).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ LeftEig)
    (hψ_compat_graph : ∀ u ∈ SlitPatch ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u))
    (hψ_compat_origin :
      (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback)
    (columns : Fin 17 → Base → Period)
    (hcolumns : ∀ j, ContinuousAt (columns j) 0)
    (hcolumns_zero : ∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 SlitPowers) appendixPin.limitPullback (Pi.single j 1)))
    (e : Base → Period ≃ₗ[ℂ] Period)
    (hcolumns_compat_motion : ∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ j,
      columns j u = flattenGraph (Mblock(j)))
    (he_compat_chart : ∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ v,
      e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v)
    (hderivative : ∀ u ∈ SlitPatch ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u) →
      ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
        flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1))
    (X : Over (Spec ↧ℂ))
    [xGroup : GrpObj X] [xComm : IsCommMonObj X]
    [xIntegral : IsIntegral X.left] [xSmooth : Smooth X.hom]
    [xProjective : IsProjective X.hom] :
    G34TheoremAStatement X := by
  let restrictedIdeal (i : cycleIndex) (p : cycleSpace i) (j : Fin (wordLength i)) :
      ((F).univ (cycleProjection i p)).X.left.IdealSheafData :=
    let H := hilbertSpace (hilbertPoly i j).val (hilbertPoly i j).property
    let m := cycleProjection i p
    let a : pullback relativeA.total.hom (q m).left ⟶ pullback relativeA.total.hom H.hom :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ hilbertPoint i p j) (by
        rw [Category.assoc, hHilbertBase, pullback.condition])
    (universalIdeal (hilbertPoly i j).val (hilbertPoly i j).property).comap
        ((fibreIso m).inv.left ≫ a)
  have hSpread : ∃ C : Set (Set B), C.Countable ∧
      (∀ Z ∈ C, IsClosedAnalytic E Z) ∧ {m | wtr_WeilAlg ((F).univ m)} = ⋃₀ C := by
    letI := wtr_domain_simplyConnectedSpace 4
    let S : ∀ m, Submodule ℚ (HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m))) :=
      fun m ↦ weilClassOf (finiteBetti_abelian ((F).univ m).X)
        (spec_bettiDeRhamIso_abelian ((F).univ m).X)
        (hodgeDecomposition_of_abelian ((F).univ m).X)
        (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W
        (((F).member m).polarized.isWeilType)
    obtain ⟨frame, W, hPath, hImage⟩ :=
      exists_transportFrame origin _ L.fiber mark (fun path ↦ L.transport path) S hflat
    exact weilAlgLocusSpreading (F).univ frame W (fun m _ ↦ hImage m)
      (fun m ↦ ((F).member m).polarized.isWeilType)
      { «ι» := cycleIndex
        dim := cycleDim
        P := cycleSpace
        π := cycleProjection
        proper := hCycleProper
        holomorphic := hCycleHolomorphic
        cls := cycleClass
        cls_locallyConstant := hCycleLocallyConstant
        incidence := fun m v ↦ ⟨hRelative frame hPath m v, by
          rintro ⟨i, p, rfl, rfl⟩
          rw [hCycleClass frame hPath i p]
          refine ⟨_, AddSubmonoid.sum_mem _ (fun j _ ↦ ?_), rfl⟩
          have hSlot : cycleIdeal i p j = restrictedIdeal i p j := hHilbertIdeal i p j
          rw [hSlot]
          exact restricted_cycle_class_effective _ (restrictedIdeal i p j)⟩ }
  let S := {u : Base // u ∈ SlitPatch ∩ (germ : Set Base)}
  let select (u : S) := retainedSmoothingSelector ⟨u.val, u.property.1⟩
  let fibre (u : S) := (Prym).fiber (select u)
  let Ψ := g34_retained_periodMap_on_germ slitPin curvePin appendixPin winding hWinding hdual hperiod hframe_compat_scalarExtension seed retainedMark hJ hpol period mapsTo limitPeriod filtration_eq positiveMark principalPath
      germ hgerm han chart ψ hψ hscale
      hperiod_compat_marking hperiod_compat_vhs hψ_compat_graph hψ_compat_origin columns hcolumns hcolumns_zero e
      hcolumns_compat_motion he_compat_chart hderivative
  exact g34b_theoremA_of_boundary_using_isog_transport F fibre
    (fun u ↦ g34h_fiber_polarized Prym (select u))
    (fun u ↦ marked_geometric_parabolic_polarization (select u))
    Ψ (fun u ↦ hCor47 u u.property) hSpread X

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Theorem B, assembly from explicit premises with geometric compensation.
Implication from the marked Theorem A inputs and the geometric compensation construction.
Source: G34 v1.5, §10, Theorem B and Proposition 10.2 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
Actual-family nonvacuity is not checked; only the model case. -/
theorem g34_actual_theoremB_of_premises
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
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j x) =
      (b2b_dualLocalSystem SlitPeriods).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor SlitData hr href lift).val (atAnchor SlitData hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((SlitPeriods).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (SlitReturn(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' SlitLog(j)))
    (seed : wtr_Domain 4)
    (retainedMark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction retainedMark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization retainedMark)
    (period : Base → Period)
    (mapsTo : MapsTo period SlitPatch (wtr_Domain 4 : Set Period))
    (limitPeriod : Base → Period)
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration retainedMark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (hCor47 : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      wtr_WeilAlg ((Prym).fiber (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (han : AnalyticOnNhd ℂ period (SlitPatch ∩ (germ : Set Base)))
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (hψ : AnalyticAt ℂ ψ 0)
    (hscale : ∀ u ∈ SlitPatch ∩ (germ : Set Base), (fun j ↦ u j / ((SlitData).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint SlitData b hb))
    (hperiod_compat_vhs : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint SlitData b hb)) →
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (SlitData).variation (fun _ ↦ (SlitData).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ LeftEig)
    (hψ_compat_graph : ∀ u ∈ SlitPatch ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u))
    (hψ_compat_origin :
      (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback)
    (columns : Fin 17 → Base → Period)
    (hcolumns : ∀ j, ContinuousAt (columns j) 0)
    (hcolumns_zero : ∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 SlitPowers) appendixPin.limitPullback (Pi.single j 1)))
    (e : Base → Period ≃ₗ[ℂ] Period)
    (hcolumns_compat_motion : ∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ j,
      columns j u = flattenGraph (Mblock(j)))
    (he_compat_chart : ∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ v,
      e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v)
    (hderivative : ∀ u ∈ SlitPatch ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u) →
      ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
        flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1))
    (A : Over (Spec ↧ℂ))
    [aGroup : GrpObj A] [aComm : IsCommMonObj A]
    [aIntegral : IsIntegral A.left] [aSmooth : Smooth A.hom]
    [aProjective : IsProjective A.hom] :
    G34TheoremBStatement A :=
  g34f_theoremB_of_theoremA A (fun X ↦
    g34_actual_theoremA_of_premises L mark degreeOneMark hDegreeOnePeriods cohomologyMark hMark hTransport hflat
      minimumDegree hGrowth M relativeA q hqOrbit fibreIso hilbertSpace universalIdeal
      cycleIndex cycleDim cycleSpace cycleProjection cycleClass wordLength hilbertPoly hilbertPoint
      resolvedSource resolvedProjection resolvedPoint resolvedSlot hResolvedOverOrbit hResolvedSlotOver hResolvedSlotPoint
      goodIndex goodSource goodProjection goodWordIndex goodToResolved hGoodProjection hGoodProper hGoodWordComparison
      hHilbertBase cycleIdeal hHilbertIdeal
      hCycleProper hCycleHolomorphic hCycleLocallyConstant hCycleClass hRelative slitPin curvePin appendixPin winding hWinding hdual hperiod hframe_compat_scalarExtension seed retainedMark hJ hpol period mapsTo limitPeriod filtration_eq positiveMark principalPath
      germ hgerm hCor47 han chart ψ hψ hscale
      hperiod_compat_marking hperiod_compat_vhs hψ_compat_graph hψ_compat_origin columns hcolumns hcolumns_zero e
      hcolumns_compat_motion he_compat_chart hderivative X)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Theorem C, general variant, assembly from explicit premises.
Implication from the marked Theorem B inputs and the indicated power comparison.
Source: G34 v1.5, §11, Theorem C and Theorem 11.2 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
Actual-family nonvacuity is not checked; only the model case. -/
theorem g34_actual_theoremC_general_of_premises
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
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j x) =
      (b2b_dualLocalSystem SlitPeriods).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor SlitData hr href lift).val (atAnchor SlitData hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((SlitPeriods).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (SlitReturn(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' SlitLog(j)))
    (seed : wtr_Domain 4)
    (retainedMark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction retainedMark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization retainedMark)
    (period : Base → Period)
    (mapsTo : MapsTo period SlitPatch (wtr_Domain 4 : Set Period))
    (limitPeriod : Base → Period)
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration retainedMark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (hCor47 : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      wtr_WeilAlg ((Prym).fiber (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (han : AnalyticOnNhd ℂ period (SlitPatch ∩ (germ : Set Base)))
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (hψ : AnalyticAt ℂ ψ 0)
    (hscale : ∀ u ∈ SlitPatch ∩ (germ : Set Base), (fun j ↦ u j / ((SlitData).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint SlitData b hb))
    (hperiod_compat_vhs : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint SlitData b hb)) →
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (SlitData).variation (fun _ ↦ (SlitData).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ LeftEig)
    (hψ_compat_graph : ∀ u ∈ SlitPatch ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u))
    (hψ_compat_origin :
      (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback)
    (columns : Fin 17 → Base → Period)
    (hcolumns : ∀ j, ContinuousAt (columns j) 0)
    (hcolumns_zero : ∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 SlitPowers) appendixPin.limitPullback (Pi.single j 1)))
    (e : Base → Period ≃ₗ[ℂ] Period)
    (hcolumns_compat_motion : ∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ j,
      columns j u = flattenGraph (Mblock(j)))
    (he_compat_chart : ∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ v,
      e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v)
    (hderivative : ∀ u ∈ SlitPatch ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u) →
      ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
        flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1))
    (A : Over (Spec ↧ℂ))
    [aGroup : GrpObj A] [aComm : IsCommMonObj A]
    [aIntegral : IsIntegral A.left] [aSmooth : Smooth A.hom]
    [aProjective : IsProjective A.hom]
    {K : Type*} [fieldK : Field K] [algebraK : Algebra ℚ K]
    {r : ℕ}
    (θ : K →ₐ[ℚ] AbelianEnd0 A) (u : K)
    (hu : u ^ 2 = -algebraMap ℚ K 3) (hL : Algebra.adjoin ℚ {u} = ⊤) (pol : HQ A 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hRos : IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf A) pol) (pwAction A θ u))
    (hGk : letI := (finiteBetti_abelian A).finite 1
      HodgeLieIsGk (abelianWeightOneHodgeStructure A).H
        (abelianWeightOneHodgeStructure A).isInternal
        (polarizationForm (torusCohomology_cupProductOf A) hη) (pwActionRange A θ)
        (pwAction A θ u))
    (hPos : PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hη)
    (hDim : TopologicalSpace.dim A.left = 6)
    (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, hodgeClasses ℚ (g3_power A r) p ≤ algebraicCycleClassSpan (g3_power A r) p :=
  let power := g3_powerData A r
  skelg34_theoremC A
    (g34_actual_theoremB_of_premises L mark degreeOneMark hDegreeOnePeriods cohomologyMark hMark hTransport hflat
      minimumDegree hGrowth M relativeA q hqOrbit fibreIso hilbertSpace universalIdeal
      cycleIndex cycleDim cycleSpace cycleProjection cycleClass wordLength hilbertPoly hilbertPoint
      resolvedSource resolvedProjection resolvedPoint resolvedSlot hResolvedOverOrbit hResolvedSlotOver hResolvedSlotPoint
      goodIndex goodSource goodProjection goodWordIndex goodToResolved hGoodProjection hGoodProper hGoodWordComparison
      hHilbertBase cycleIdeal hHilbertIdeal
      hCycleProper hCycleHolomorphic hCycleLocallyConstant hCycleClass hRelative slitPin curvePin appendixPin winding hWinding hdual hperiod hframe_compat_scalarExtension seed retainedMark hJ hpol period mapsTo limitPeriod filtration_eq positiveMark principalPath
      germ hgerm hCor47 han chart ψ hψ hscale
      hperiod_compat_marking hperiod_compat_vhs hψ_compat_graph hψ_compat_origin columns hcolumns hcolumns_zero e
      hcolumns_compat_motion he_compat_chart hderivative A)
    θ u hu hL pol hη hRos hGk hPos hDim power (ccm6_hPull power θ)
    (hc9k_cycleClassMultiplicative (g3_power A r)) h11

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Theorem C, lefschetz variant, assembly from explicit premises.
Implication from the marked Theorem B inputs and the indicated power comparison.
Source: G34 v1.5, §11, Theorem C and Theorem 11.2 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
Actual-family nonvacuity is not checked; only the model case. -/
theorem g34_actual_theoremC_lefschetz_of_premises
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
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j x) =
      (b2b_dualLocalSystem SlitPeriods).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor SlitData hr href lift).val (atAnchor SlitData hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((SlitPeriods).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (SlitReturn(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' SlitLog(j)))
    (seed : wtr_Domain 4)
    (retainedMark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction retainedMark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization retainedMark)
    (period : Base → Period)
    (mapsTo : MapsTo period SlitPatch (wtr_Domain 4 : Set Period))
    (limitPeriod : Base → Period)
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration retainedMark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (hCor47 : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      wtr_WeilAlg ((Prym).fiber (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (han : AnalyticOnNhd ℂ period (SlitPatch ∩ (germ : Set Base)))
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (hψ : AnalyticAt ℂ ψ 0)
    (hscale : ∀ u ∈ SlitPatch ∩ (germ : Set Base), (fun j ↦ u j / ((SlitData).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint SlitData b hb))
    (hperiod_compat_vhs : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint SlitData b hb)) →
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (SlitData).variation (fun _ ↦ (SlitData).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ LeftEig)
    (hψ_compat_graph : ∀ u ∈ SlitPatch ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u))
    (hψ_compat_origin :
      (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback)
    (columns : Fin 17 → Base → Period)
    (hcolumns : ∀ j, ContinuousAt (columns j) 0)
    (hcolumns_zero : ∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 SlitPowers) appendixPin.limitPullback (Pi.single j 1)))
    (e : Base → Period ≃ₗ[ℂ] Period)
    (hcolumns_compat_motion : ∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ j,
      columns j u = flattenGraph (Mblock(j)))
    (he_compat_chart : ∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ v,
      e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v)
    (hderivative : ∀ u ∈ SlitPatch ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u) →
      ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
        flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1))
    (A : Over (Spec ↧ℂ))
    [aGroup : GrpObj A] [aComm : IsCommMonObj A]
    [aIntegral : IsIntegral A.left] [aSmooth : Smooth A.hom]
    [aProjective : IsProjective A.hom]
    {K : Type*} [fieldK : Field K] [algebraK : Algebra ℚ K]
    {r : ℕ}
    (θ : K →ₐ[ℚ] AbelianEnd0 A) (u : K)
    (hu : u ^ 2 = -algebraMap ℚ K 3) (hL : Algebra.adjoin ℚ {u} = ⊤) (pol : HQ A 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hRos : IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf A) pol) (pwAction A θ u))
    (hGk : letI := (finiteBetti_abelian A).finite 1
      HodgeLieIsGk (abelianWeightOneHodgeStructure A).H
        (abelianWeightOneHodgeStructure A).isInternal
        (polarizationForm (torusCohomology_cupProductOf A) hη) (pwActionRange A θ)
        (pwAction A θ u))
    (hPos : PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hη)
    (hDim : TopologicalSpace.dim A.left = 6) :
    ∀ p : ℕ, hodgeClasses ℚ (g3_power A r) p ≤ algebraicCycleClassSpan (g3_power A r) p :=
  let power := g3_powerData A r
  papl_skelg34_theoremC A
    (g34_actual_theoremB_of_premises L mark degreeOneMark hDegreeOnePeriods cohomologyMark hMark hTransport hflat
      minimumDegree hGrowth M relativeA q hqOrbit fibreIso hilbertSpace universalIdeal
      cycleIndex cycleDim cycleSpace cycleProjection cycleClass wordLength hilbertPoly hilbertPoint
      resolvedSource resolvedProjection resolvedPoint resolvedSlot hResolvedOverOrbit hResolvedSlotOver hResolvedSlotPoint
      goodIndex goodSource goodProjection goodWordIndex goodToResolved hGoodProjection hGoodProper hGoodWordComparison
      hHilbertBase cycleIdeal hHilbertIdeal
      hCycleProper hCycleHolomorphic hCycleLocallyConstant hCycleClass hRelative slitPin curvePin appendixPin winding hWinding hdual hperiod hframe_compat_scalarExtension seed retainedMark hJ hpol period mapsTo limitPeriod filtration_eq positiveMark principalPath
      germ hgerm hCor47 han chart ψ hψ hscale
      hperiod_compat_marking hperiod_compat_vhs hψ_compat_graph hψ_compat_origin columns hcolumns hcolumns_zero e
      hcolumns_compat_motion he_compat_chart hderivative A)
    θ u hu hL pol hη hRos hGk hPos hDim power (ccm6_hPull power θ)
    (hc9k_cycleClassMultiplicative (g3_power A r))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Theorem C, cup variant, assembly from explicit premises.
Implication from the marked Theorem B inputs and the indicated power comparison.
Source: G34 v1.5, §11, Theorem C and Theorem 11.2 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
Actual-family nonvacuity is not checked; only the model case. -/
theorem g34_actual_theoremC_cup_of_premises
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
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j x) =
      (b2b_dualLocalSystem SlitPeriods).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor SlitData hr href lift).val (atAnchor SlitData hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((SlitPeriods).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (SlitReturn(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' SlitLog(j)))
    (seed : wtr_Domain 4)
    (retainedMark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction retainedMark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization retainedMark)
    (period : Base → Period)
    (mapsTo : MapsTo period SlitPatch (wtr_Domain 4 : Set Period))
    (limitPeriod : Base → Period)
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration retainedMark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (hCor47 : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      wtr_WeilAlg ((Prym).fiber (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (han : AnalyticOnNhd ℂ period (SlitPatch ∩ (germ : Set Base)))
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (hψ : AnalyticAt ℂ ψ 0)
    (hscale : ∀ u ∈ SlitPatch ∩ (germ : Set Base), (fun j ↦ u j / ((SlitData).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint SlitData b hb))
    (hperiod_compat_vhs : ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint SlitData b hb)) →
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (SlitData).variation (fun _ ↦ (SlitData).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ LeftEig)
    (hψ_compat_graph : ∀ u ∈ SlitPatch ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u))
    (hψ_compat_origin :
      (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback)
    (columns : Fin 17 → Base → Period)
    (hcolumns : ∀ j, ContinuousAt (columns j) 0)
    (hcolumns_zero : ∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 SlitPowers) appendixPin.limitPullback (Pi.single j 1)))
    (e : Base → Period ≃ₗ[ℂ] Period)
    (hcolumns_compat_motion : ∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ j,
      columns j u = flattenGraph (Mblock(j)))
    (he_compat_chart : ∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ v,
      e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v)
    (hderivative : ∀ u ∈ SlitPatch ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u) →
      ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
        flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1))
    (A : Over (Spec ↧ℂ))
    [aGroup : GrpObj A] [aComm : IsCommMonObj A]
    [aIntegral : IsIntegral A.left] [aSmooth : Smooth A.hom]
    [aProjective : IsProjective A.hom]
    {K : Type*} [fieldK : Field K] [algebraK : Algebra ℚ K]
    {r : ℕ}
    (θ : K →ₐ[ℚ] AbelianEnd0 A) (u : K)
    (hu : u ^ 2 = -algebraMap ℚ K 3) (hL : Algebra.adjoin ℚ {u} = ⊤) (pol : HQ A 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hRos : IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf A) pol) (pwAction A θ u))
    (hGk : letI := (finiteBetti_abelian A).finite 1
      HodgeLieIsGk (abelianWeightOneHodgeStructure A).H
        (abelianWeightOneHodgeStructure A).isInternal
        (polarizationForm (torusCohomology_cupProductOf A) hη) (pwActionRange A θ)
        (pwAction A θ u))
    (hPos : PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hη)
    (hDim : TopologicalSpace.dim A.left = 6) :
    ∀ p : ℕ, hodgeClasses ℚ (g3_power A r) p ≤ algebraicCycleClassSpan (g3_power A r) p :=
  let power := g3_powerData A r
  papw_skelg34_theoremC A
    (g34_actual_theoremB_of_premises L mark degreeOneMark hDegreeOnePeriods cohomologyMark hMark hTransport hflat
      minimumDegree hGrowth M relativeA q hqOrbit fibreIso hilbertSpace universalIdeal
      cycleIndex cycleDim cycleSpace cycleProjection cycleClass wordLength hilbertPoly hilbertPoint
      resolvedSource resolvedProjection resolvedPoint resolvedSlot hResolvedOverOrbit hResolvedSlotOver hResolvedSlotPoint
      goodIndex goodSource goodProjection goodWordIndex goodToResolved hGoodProjection hGoodProper hGoodWordComparison
      hHilbertBase cycleIdeal hHilbertIdeal
      hCycleProper hCycleHolomorphic hCycleLocallyConstant hCycleClass hRelative slitPin curvePin appendixPin winding hWinding hdual hperiod hframe_compat_scalarExtension seed retainedMark hJ hpol period mapsTo limitPeriod filtration_eq positiveMark principalPath
      germ hgerm hCor47 han chart ψ hψ hscale
      hperiod_compat_marking hperiod_compat_vhs hψ_compat_graph hψ_compat_origin columns hcolumns hcolumns_zero e
      hcolumns_compat_motion he_compat_chart hderivative A)
    θ u hu hL pol hη hRos hGk hPos hDim power (ccm6_hPull power θ)
    (hc9k_papw_PWCupClosed A θ u 3 hu _ power)

end HodgeLean.Foundations.Program.G34Native
