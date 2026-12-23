module

public import HodgeLean.Foundations.Library.ChernWhitney.LineChernExponentialStepsDefs
public import HodgeLean.Foundations.Library.BundleThom.Thom
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawRelativeBoundaryLift
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ComplexNormalRawBoundary
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ActualRelativeCochain
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! # Construction of a relative cocycle with logarithmic chart primitives -/

public noncomputable section

open AlgebraicTopology.Singular Bundle CategoryTheory TopologicalSpace
open HodgeLean.Foundations.BundleResolution HodgeLean.Foundations.BundleThom
open HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Library.ChernWhitney.ExistsLineLogarithmicRelativeObstructionProofs

-- Lift the literal cochain using the split inclusion of chains, and correct its
-- differential by the difference of two cohomologous relative representatives.
private theorem rawLogarithmicPrimitive (T : TopCat) {U W : Opens T} (i : U ⟶ W)
    (u : C(U, {z : ℂ // z ≠ 0})) (c : (RelativeCochainComplex ℚ (openInclusionPair T i)).cycles 2)
    (hc : rawOneRelativeBoundary T i (logarithmicRawOneClass T U u) =
      (RelativeCochainComplex ℚ (openInclusionPair T i)).homologyπ 2 c) :
    ∃ b : (openRawSingularCochainComplex ℚ T W).X 1,
      (openRawSingularRestriction ℚ T i).f 1 b = logarithmicRawOneCochain T U u ∧
      (openRawSingularCochainComplex ℚ T W).d 1 2 b =
        (HomologicalComplex.linearDualMap (relativeChainProjection ℚ (openInclusionPair T i))).f 2
          ((RelativeCochainComplex ℚ (openInclusionPair T i)).iCycles 2 c) := by
  let P := openInclusionPair T i
  let A := openRawSingularCochainComplex ℚ T W
  let K := RelativeCochainComplex ℚ P
  let ρ := openRawSingularRestriction ℚ T i
  let j := HomologicalComplex.linearDualMap (relativeChainProjection ℚ P)
  let R := ((chainPairFunctor ℚ).obj P).right
  let a := ((chainPairFunctor ℚ).obj P).hom
  let s := (relativeChainMap_isSplitMono ℚ P 1).exists_splitMono.some
  let b : A.X 1 := (logarithmicRawOneCochain T U u).comp s.retraction.hom
  have hb : ρ.f 1 b = logarithmicRawOneCochain T U u := by
    change (logarithmicRawOneCochain T U u).comp (a.f 1 ≫ s.retraction).hom = _
    rw [s.id]
    rfl
  let w : Module.Dual ℚ (R.X 2) := A.d 1 2 b
  have hw : w.comp (a.f 2).hom = 0 := by
    change ρ.f 2 (A.d 1 2 b) = 0
    rw [← ConcreteCategory.comp_apply, ← ρ.comm, ConcreteCategory.comp_apply, hb]
    exact logarithmicRawOneCochain_coboundary T U u
  have hwd : w.comp (R.d 3 2).hom = 0 := by
    change A.d 2 3 (A.d 1 2 b) = 0
    rw [← ConcreteCategory.comp_apply, A.d_comp_d]
    rfl
  let v := relativeCochainOfAmbient ℚ P 2 w hw
  let hv := relativeCochainOfAmbient_cocycle ℚ P 2 3 w hw hwd
  have hnext := (ComplexShape.up ℕ).next_eq' (show 2 + 1 = 3 from rfl)
  let c₀ : K.cycles 2 := K.cyclesMk v 3 hnext hv
  have hproj : j.f 2 (K.iCycles 2 c₀) = A.d 1 2 b := by
    have hi : K.iCycles 2 c₀ = v := K.i_cyclesMk v 3 hnext hv
    rw [hi]
    exact relativeCochainOfAmbient_projection ℚ P 2 w hw
  have hc₀ := rawOneRelativeBoundary_of_lift T i b (logarithmicRawOneCycle T U u) c₀
    (hb.trans (logarithmicRawOneCycle_ι T U u).symm) hproj.symm
  change rawOneRelativeBoundary T i (logarithmicRawOneClass T U u) =
    K.homologyπ 2 c₀ at hc₀
  have hclass : K.homologyπ 2 (c - c₀) = 0 := by
    rw [map_sub, ← hc, ← hc₀, sub_self]
  let S := ShortComplex.mk (K.toCycles 1 2) (K.homologyπ 2) (K.toCycles_comp_homologyπ 1 2)
  have hexact : S.Exact := ShortComplex.exact_of_g_is_cokernel S (K.homologyIsCokernel 1 2 ((ComplexShape.up ℕ).prev_eq' (show 1 + 1 = 2 from rfl)))
  obtain ⟨v₁, hv₁⟩ := S.moduleCat_exact_iff.mp hexact (c - c₀) hclass
  have hv₁' : K.d 1 2 v₁ = K.iCycles 2 c - K.iCycles 2 c₀ := by
    have h := congrArg (fun x => K.iCycles 2 x) hv₁
    simpa only [S, ← ConcreteCategory.comp_apply, K.toCycles_i, map_sub] using h
  let correction : A.X 1 := j.f 1 v₁
  have hz : ρ.f 1 correction = 0 := by
    change v₁.comp (a.f 1 ≫ (relativeChainProjection ℚ P).f 1).hom = 0
    have h := HomologicalComplex.congr_hom
      (Limits.cokernel.condition a) 1
    change a.f 1 ≫ (relativeChainProjection ℚ P).f 1 = 0 at h
    rw [h]
    ext x
    exact v₁.map_zero
  refine ⟨b + correction, ?_, ?_⟩
  · change ρ.f 1 (b + correction) = _
    rw [map_add, hb, hz]
    exact add_zero (logarithmicRawOneCochain T U u)
  · have hj : A.d 1 2 correction = j.f 2 (K.d 1 2 v₁) :=
      ConcreteCategory.congr_hom (j.comm 1 2) v₁
    change A.d 1 2 (b + correction) = j.f 2 (K.iCycles 2 c)
    rw [map_add, hj, hv₁', map_sub, hproj]
    exact (add_comm (A.d 1 2 b) _).trans (sub_add_cancel (j.f 2 (K.iCycles 2 c)) _)

theorem exists_normalized_chart_lifts
    {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (L : I1ComplexBundle B 1) :
    ∃ c : (RelativeCochainComplex ℚ (TopPair.ofSubset
      (X := i1_totalSpace 1 L.fibre) (i1_zeroSupport 1 L.fibre)ᶜ)).cycles 2,
      HasLineLogarithmicChartLifts L c ∧
        (RelativeCochainComplex ℚ _).homologyπ 2 c = i1_bundleThom 1 L.fibre := by
  let E := L.fibre
  let P := TopPair.ofSubset (X := i1_totalSpace 1 E) (i1_zeroSupport 1 E)ᶜ
  let K := RelativeCochainComplex ℚ P
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 2)).1 inferInstance
    (i1_bundleThom 1 E)
  refine ⟨c, ?_, hc⟩
  intro e he
  letI := he
  let T := i1_totalSpace 1 E
  let W : Opens T := ⟨e.source, e.open_source⟩
  let S := i1_zeroSupport 1 E
  let hS := i1_zeroSupport_isClosed 1 E
  let U := W ⊓ (⟨Sᶜ, hS.isOpen_compl⟩ : Opens T)
  let i : U ⟶ W := Opens.infLELeft W _
  let j : openInclusionPair T i ⟶ i1_chartPair 1 E e :=
    (openIntersectionPairIsoSupportComplement T S hS W).hom
  let q := i1_chartInclusion 1 E e
  let f := j ≫ i1_chartNormal 1 E e
  let F := relativeCochainComplexMap ℚ (j ≫ q)
  let c' := HomologicalComplex.cyclesMap F 2 c
  have hc' : (RelativeCochainComplex ℚ (openInclusionPair T i)).iCycles 2 c' =
      F.f 2 (K.iCycles 2 c) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F 2) c
  have ht : relativeCohomologyMap ℚ 2 q (i1_bundleThom 1 E) = i1_chartOrientation 1 E e :=
    Classical.choose_spec (i1_bundleThom_exists_unique 1 E).exists e he
  obtain ⟨b, hb, hd⟩ := rawLogarithmicPrimitive T i
    (complexNormalCoordinateUnit.comp (TopPair.Hom.snd f).hom) c' (by
      rw [complexNormal_raw_boundary_normalized T i f]
      have hn := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F 2) c
      change relativeCohomologyMap ℚ 2 (j ≫ q) (K.homologyπ 2 c) =
        (RelativeCochainComplex ℚ (openInclusionPair T i)).homologyπ 2 c' at hn
      refine Eq.trans ?_ hn
      rw [hc, relativeCohomologyMap_comp ℚ 2 j q, LinearMap.comp_apply, ht]
      change relativeCohomologyMap ℚ 2 (j ≫ i1_chartNormal 1 E e) _ = _
      rw [relativeCohomologyMap_comp ℚ 2 j (i1_chartNormal 1 E e), LinearMap.comp_apply]
      rfl)
  exact ⟨b, hb, hd.trans (congrArg _ hc')⟩

end HodgeLean.Foundations.Library.ChernWhitney.ExistsLineLogarithmicRelativeObstructionProofs
