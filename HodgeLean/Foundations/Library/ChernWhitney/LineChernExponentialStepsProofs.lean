module

public import HodgeLean.Foundations.Library.ChernWhitney.LineChernExponentialStepsDefs
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonDefs
import HodgeLean.Foundations.Library.ChernWhitney.ExistsLogarithmicFrameExtensionOfAnalyticFramesProofs
import HodgeLean.Foundations.Library.ChernWhitney.ExistsLineLogarithmicRelativeObstructionProofs
import HodgeLean.Foundations.Library.ChernWhitney.LogarithmicZeroSectionPrimitivesProofs
import HodgeLean.Foundations.Library.Topology.ConstantQuotientLifts
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularQuotientClosedOne

/-! # Proofs for the Euler and exponential-boundary comparison -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations.BundleResolution HodgeLean.Foundations.BundleThom
open HodgeLean.Foundations.Curves.Picard.LineBundles HodgeLean.Foundations.Program
open HodgeLean.Topology.RationalSheafComparison
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Library.ChernWhitney.LineChernExponentialStepsProofs

theorem exists_lineLogarithmicRelativeObstruction_aux
    {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (E : I1ComplexBundle B 1) :
    ∃ c : (RelativeCochainComplex ℚ (TopPair.ofSubset
      (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ)).cycles 2,
      HasLineLogarithmicChartLifts E c ∧
        (RelativeCochainComplex ℚ _).homologyπ 2 c = i1_bundleThom 1 E.fibre := by
  exact ExistsLineLogarithmicRelativeObstructionProofs.exists_normalized_chart_lifts E

theorem lineLogarithmicRelativeObstruction_lift_aux
    {B : Type} [TopologicalSpace B] [T2Space B]
    (hpara : ∀ U : Opens B, ParacompactSpace U)
    (hB : ∀ (x : B) (U : Opens B), x ∈ U →
      ∃ V : Opens B, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (E : I1ComplexBundle B 1) (D : LineBundleFrameCharts E)
    (Q : LineLogarithmicExtension D)
    (c : (RelativeCochainComplex ℚ (TopPair.ofSubset
      (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ)).cycles 2)
    (hc : HasLineLogarithmicChartLifts E c) :
    ∃ m : Q.middle ⟶ singularCochainSheaf ℚ (TopCat.of B) 1,
      Q.inclusion ≫ m = singularQuotientToOne (TopCat.of B) ∧
      m ≫ (singularCochainSheafComplex ℚ (TopCat.of B)).d 1 2 =
        Q.projection ≫ (-lineLogarithmicZeroSectionCocycle E c) := by
  let T := TopCat.of B
  obtain ⟨b, hdb, hdiff⟩ :=
    LogarithmicZeroSectionPrimitivesProofs.exists_compatible_logarithmic_zeroSection_primitives
      hpara hB E D c hc
  have hclosed : singularQuotientToOne T ≫ (singularCochainSheafComplex ℚ T).d 1 2 = 0 := by
    change singularQuotientToOne T ≫ singularCochainSheafCoboundary ℚ T 1 = 0
    rw [← singularQuotientClosedOne_ι, Category.assoc, Limits.kernel.condition, Limits.comp_zero]
  apply exists_sheafMorphism_of_local_lifts_of_one D.opens D.cover
    Q.inclusion Q.projection Q.zero Q.exact (singularQuotientToOne T) _ hclosed
    (-lineLogarithmicZeroSectionCocycle E c) Q.lift b Q.lift_one
  · intro i
    rw [Q.lift_one i]
    exact hdb i
  · intro i k
    obtain ⟨q, hq, hq'⟩ := Q.overlap i k
    exact ⟨q, hq, (hdiff i k).trans hq'.symm⟩

theorem lineLogarithmicRelativeObstruction_zeroPullback_of_lift_aux
    {B : Type} [TopologicalSpace B]
    (hB : ∀ (x : B) (U : Opens B), x ∈ U →
      ∃ V : Opens B, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (E : I1ComplexBundle B 1) (D : LineBundleFrameCharts E)
    (Q : LineLogarithmicExtension D)
    (c : (RelativeCochainComplex ℚ (TopPair.ofSubset
      (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ)).cycles 2)
    (m : Q.middle ⟶ singularCochainSheaf ℚ (TopCat.of B) 1)
    (hm : Q.inclusion ≫ m = singularQuotientToOne (TopCat.of B))
    (hd : m ≫ (singularCochainSheafComplex ℚ (TopCat.of B)).d 1 2 =
      Q.projection ≫ (-lineLogarithmicZeroSectionCocycle E c)) :
    HodgeLean.Topology.RationalSheafComparison.comparison (TopCat.of B) hB 2
        (i1_zeroPullback 1 E.fibre ((RelativeCochainComplex ℚ _).homologyπ 2 c)) =
      Sheaf.H.δ.{0} (singularZeroQuotient_shortExact (TopCat.of B)) 1 2 rfl
        Q.cohomologyClass := by
  let T := TopCat.of B
  let P := TopPair.ofSubset (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ
  let p := HomologicalComplex.linearDualMap (relativeChainProjection ℚ P)
  let z := singularCochainComplexMap ℚ (TopCat.ofHom (i1_zeroSection 1 E.fibre))
  let a := HomologicalComplex.cyclesMap (p ≫ z) 2 c
  let K := RelativeCochainComplex ℚ P
  let L := SingularCochainComplex ℚ T
  have hmaps : (K.homologyπ 2 ≫ HomologicalComplex.homologyMap p 2) ≫
      HomologicalComplex.homologyMap z 2 = HomologicalComplex.cyclesMap (p ≫ z) 2 ≫
        L.homologyπ 2 := calc
    _ = K.homologyπ 2 ≫ (HomologicalComplex.homologyMap p 2 ≫
        HomologicalComplex.homologyMap z 2) := Category.assoc _ _ _
    _ = K.homologyπ 2 ≫ HomologicalComplex.homologyMap (p ≫ z) 2 :=
      congrArg (fun v : K.homology 2 ⟶ L.homology 2 => K.homologyπ 2 ≫ v)
        (HomologicalComplex.homologyMap_comp p z 2).symm
    _ = HomologicalComplex.cyclesMap (p ≫ z) 2 ≫ L.homologyπ 2 :=
      HomologicalComplex.homologyπ_naturality (p ≫ z) 2
  have hclass : i1_zeroPullback 1 E.fibre ((RelativeCochainComplex ℚ P).homologyπ 2 c) =
      L.homologyπ 2 a :=
    ConcreteCategory.congr_hom hmaps c
  have hcochain : (SingularCochainComplex ℚ T).iCycles 2 a =
      (p ≫ z).f 2 ((RelativeCochainComplex ℚ P).iCycles 2 c) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (p ≫ z) 2) c
  refine (congrArg (comparison T hB 2) hclass).trans
    (comparison_homologyπ_eq_boundary_of_lift T hB Q.inclusion Q.projection Q.zero Q.exact a m hm ?_)
  rw [hcochain]
  exact hd

theorem exists_logarithmicFrameExtension_of_analyticFrames_aux
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (E : I1ComplexBundle (ComplexPoint Y) 1) (D : LineBundleFrameCharts E)
    (A : AnalyticLine Y) (F : FrameExtension A) (h : D.RealizesAnalyticLine A) :
    ∃ Q : LineLogarithmicExtension D,
      Q.cohomologyClass = Sheaf.H.map.{0} (unitRationalQuotient Y) 1 F.picardClass := by
  obtain ⟨e, he⟩ := h
  exact ExistsLogarithmicFrameExtensionOfAnalyticFramesProofs.frameExtensionPushout Y E D A F e he

theorem exists_analyticFrames_of_evaluatedPullback_aux
    {T : Type} [TopologicalSpace T]
    {Z Y : Over (Spec ↧ℂ)} [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (L : Line Z.left) (f : Y ⟶ Z) (j : C(ComplexPoint Y, T))
    (core : VectorBundleCore ℂ T (Fin 1 → ℂ) L.frameCover.cocycle.I)
    (hbase : ∀ i, j ⁻¹' core.baseSet i =
      Point.overOpen (f.left ⁻¹ᵁ L.frameCover.cocycle.opens i))
    (htransition : ∀ i k (y : ComplexPoint Y),
      y ∈ Point.overOpen (f.left ⁻¹ᵁ
        (L.frameCover.cocycle.opens i ⊓ L.frameCover.cocycle.opens k)) →
      core.coordChange i k (j y) =
        Point.evaluate (f.left ⁻¹ᵁ
            (L.frameCover.cocycle.opens i ⊓ L.frameCover.cocycle.opens k))
          (f.left.app _ (L.frameCover.cocycle.value i k _ inf_le_left inf_le_right :
            Γ(Z.left, L.frameCover.cocycle.opens i ⊓ L.frameCover.cocycle.opens k))) y •
          ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) :
    ∃ D : LineBundleFrameCharts (pullbackBundle (lineOfCore core) j),
      D.RealizesAnalyticLine (AnalyticPullback.analytifiedLine Y (L.pullback f.left)) := by
  let c := L.frameCover.cocycle
  let V := fun i : c.I => (TopologicalSpace.Opens.map (analyticToZariski Y)).obj
    (f.left ⁻¹ᵁ c.opens i)
  obtain ⟨e, he⟩ :=
    ExistsLogarithmicFrameExtensionOfAnalyticFramesProofs.evaluatedTransitionCoefficient L f
  let g := fun (i : c.I) (k : c.I) => holomorphicUnitContinuous Y (V i ⊓ V k)
    (transitionUnit (restrictFrame (homOfLE inf_le_left) (e i))
      (restrictFrame (homOfLE inf_le_right) (e k)) (V i ⊓ V k) le_rfl)
  let D : LineBundleFrameCharts (pullbackBundle (lineOfCore core) j) := {
    Index := c.I
    opens := V
    chart := fun i => (core.localTriv i).pullback j
    baseSet := hbase
    linear := fun i => Bundle.Trivialization.pullback_linear ℂ (core.localTriv i) j
    cover := fun y => c.covers (f.left.base y.underlying)
    transition := g
    coordChange := by
      intro i k y v
      have hi : j y.1 ∈ core.baseSet i := by
        change y.1 ∈ j ⁻¹' core.baseSet i
        rw [hbase i]
        exact y.2.1
      have hk : j y.1 ∈ core.baseSet k := by
        change y.1 ∈ j ⁻¹' core.baseSet k
        rw [hbase k]
        exact y.2.2
      have hy : j y.1 ∈ (core.localTriv i).baseSet ∩ (core.localTriv k).baseSet :=
        ⟨hi, hk⟩
      calc
        _ = (core.localTriv k ⟨j y.1, (core.localTriv i).symm (j y.1) v⟩).2 := rfl
        _ = (core.localTriv i).coordChangeL ℂ (core.localTriv k) (j y.1) v :=
          ((core.localTriv i).coordChangeL_apply (core.localTriv k) hy v).symm
        _ = core.coordChange i k (j y.1) v := core.localTriv_coordChange_eq i k hy v
        _ = (g i k y).1 • v := by
          rw [htransition i k y.1 y.2]
          simpa only [smul_apply, ContinuousLinearMap.id_apply] using
            congrArg (fun z : ℂ => z • v) (he i k y).symm }
  exact ⟨D, e, fun _ _ => rfl⟩

#print axioms exists_logarithmicFrameExtension_of_analyticFrames_aux
#print axioms exists_analyticFrames_of_evaluatedPullback_aux

#print axioms exists_lineLogarithmicRelativeObstruction_aux

end HodgeLean.Foundations.Library.ChernWhitney.LineChernExponentialStepsProofs
