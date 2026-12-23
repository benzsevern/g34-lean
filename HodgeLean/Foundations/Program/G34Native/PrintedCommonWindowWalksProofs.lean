module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindow
public import HodgeLean.Foundations.Program.G34Native.CompactChartContinuationConsumer

import all HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindowChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindowProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactDeck
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactDeckDefs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactPrintedDeckDefs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalChecks
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Subpath

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library
open HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)

open MarkedFullBaseGlobalSheet (centreCover projection sheetSubgroup centreInfinity
  includeCentre referenceParameter)
open MarkedCompactTotal hiding Total compactDeck

local notation "B" => boundary_punctured 17
local notation "X" => MarkedCompactTotal.Total
local notation "π" => (Prod.fst ∘ baseMap)

set_option maxHeartbeats 400000 in
private theorem window_closure_deck
    (hcover : IsCoveringMap projection) (h : PrintedFibreMonodromyAgreement)
    (c : B) (g : PrintedReflectionGroup) {x : X} {y : B × (centreCover c).C}
    (hxy : (x, y) ∈ closure (printedCommonWindowGraph h c)) :
    (printedCompactDeck g x, (y.1, g • y.2)) ∈ closure (printedCommonWindowGraph h c) := by
  obtain ⟨L, hL₀, hL⟩ := MarkedCompactCommonWindowProofs.window_based_lift hcover h c
  let D := centreCover c
  let q := D.puncturedMap_isQuotientCoveringMap
  let w := Classical.choose (h c)
  let a := printedWindowAnchor h c
  let k := FundamentalGroup.map (includeCentre referenceParameter)
    (centreInfinity referenceParameter) (printedStaticLoop g)
  let A (z : MarkedCompactCommonWindowProofs.WindowProduct c) :
      MarkedCompactCommonWindowProofs.WindowProduct c := (z.1, g • z.2)
  have hA : Continuous A := continuous_fst.prodMk
    (((D.holomorphic_action g).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hP (z : MarkedCompactCommonWindowProofs.WindowProduct c) :
      MarkedCompactCommonWindowProofs.windowProjection c (A z) =
        MarkedCompactCommonWindowProofs.windowProjection c z := by
    have he : D.puncturedMap (g • z.2) = D.puncturedMap z.2 :=
      Subtype.ext (D.galois.1 g z.2.val)
    unfold MarkedCompactCommonWindowProofs.windowProjection
    change (MarkedFullBaseCentredLift.centredLiftChart c _ (A z)).val =
      (MarkedFullBaseCentredLift.centredLiftChart c _ z).val
    exact Subtype.ext (Prod.ext rfl (congrArg
      (fun u : D.puncturedBase ↦ MarkedFullBaseCentredChart.centredSphereMove c z.1.val u.val)
      he))
  obtain ⟨l, hl⟩ := D.puncturedMonodromy_surjective (centreInfinity c) w (MulOpposite.op g)
  let y₀ : CompactFibre c := ⟨attach (.inl (PathSubgroupCover.sheet sheetSubgroup
    ((infinityPath c).trans (l.toPath.map (includeCentre c))))), rfl⟩
  have hmon : q.isCoveringMap.monodromy l.toPath w = q.toPermFiber (centreInfinity c) g w :=
    Subtype.ext (q.fundamentalGroupToMulOpposite_apply_eq_iff.mp hl).symm
  have hv : ((g • w.val : D.puncturedSurface).val, y₀) ∈ printedFibrePathGraph h c := by
    refine ⟨centreInfinity c, l.toPath, ?_, rfl⟩
    rw [hmon]
    rfl
  obtain ⟨z, p, hz, htarget⟩ := vertical_graph_into_window h c hv
  have hza : z = A a := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact (congrArg Prod.fst htarget).symm
    · apply Subtype.ext
      exact (congrArg Prod.snd htarget).symm
  have hattach : Function.Injective
      (fun s : MarkedFullBaseGlobalSheet.Total ↦ attach (.inl s)) :=
    globalAttachment_openEmbedding.injective
  have hmatch : L (A a) = globalDeck k (L a) := by
    apply hattach
    change attach (.inl (L (A a))) = attach (.inl (globalDeck k (L a)))
    rw [← hza, ← MarkedCompactCommonWindowProofs.window_endpoint_of_lift hcover h c L hL₀ hL z p,
      ← hz]
    have hlabel := (Classical.choose_spec (h c) l g).mpr hl
    change y₀.val = printedCompactDeck g
      (attach (.inl (PathSubgroupCover.sheet sheetSubgroup (infinityPath c)))) at hlabel
    have ha : L a = PathSubgroupCover.sheet sheetSubgroup (infinityPath c) := hL₀
    exact hlabel.trans ((compactDeck_punctured k _).trans
      (congrArg (fun s ↦ attach (.inl (globalDeck k s))) ha.symm))
  letI : PathConnectedSpace (pathComponent (MarkedCompactFibreSeam.canonicalPatchParameter c)) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  letI : PathConnectedSpace D.puncturedSurface := D.puncturedSurface_pathConnected a.2
  have hcomm : L ∘ A = globalDeck k ∘ L := by
    apply hcover.eq_of_comp_eq (L.continuous.comp hA) ((globalDeck k).continuous.comp L.continuous)
      _ a hmatch
    funext z
    exact (congrFun hL (A z)).trans ((hP z).trans
      ((congrFun hL z).symm.trans (globalDeck_over k (L z)).symm))
  let T : X × (B × D.C) → X × (B × D.C) :=
    fun v ↦ (printedCompactDeck g v.1, (v.2.1, g • v.2.2))
  have hT : Continuous T := ((printedCompactDeck g).continuous.comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      ((D.holomorphic_action g).continuous.comp (continuous_snd.comp continuous_snd)))
  have hsub : printedCommonWindowGraph h c ⊆ T ⁻¹' closure (printedCommonWindowGraph h c) := by
    rintro v ⟨z, p, hv, hy⟩
    have hp : Path (printedWindowAnchor h c) (A z) := PathConnectedSpace.somePath a (A z)
    apply subset_closure
    refine ⟨A z, hp, ?_, ?_⟩
    · change printedCompactDeck g v.1 = printedWindowEndpoint h c (A z) hp
      rw [hv, MarkedCompactCommonWindowProofs.window_endpoint_of_lift hcover h c L hL₀ hL z p,
        MarkedCompactCommonWindowProofs.window_endpoint_of_lift hcover h c L hL₀ hL (A z) hp]
      exact (compactDeck_punctured k (L z)).trans
        (congrArg (fun s ↦ attach (.inl s)) (congrFun hcomm z).symm)
    · exact congrArg (fun t : B × D.C ↦ (t.1, g • t.2)) hy
  exact closure_minimal hsub (isClosed_closure.preimage hT) hxy

set_option maxHeartbeats 400000 in
private theorem window_chart
    (hcover : IsCoveringMap projection) (h : PrintedFibreMonodromyAgreement) (c : B) :
    ∃ chart : CompactFamilyChart π (printedCommonWindow c) (centreCover c).C,
      ∀ (b : printedCommonWindow c) g x,
        chart.fibreCoordinate b
          (compactDeck (printedCommonWindowFamily hcover h) b.val g x) =
            g • chart.fibreCoordinate b x := by
  let U := printedCommonWindow c
  let D := centreCover c
  let F := printedCommonWindowFamily hcover h
  have hb : c ∈ U :=
    ⟨MarkedCompactFibreSeam.canonicalPatchParameter c, Joined.refl _, rfl⟩
  have hn : (π ⁻¹' U).Nonempty :=
    ⟨attach (.inl (PathSubgroupCover.sheet sheetSubgroup (infinityPath c))), hb⟩
  have hbase : ∀ q ∈ printedCommonWindowGraph h c, q.2.1 = π q.1 := by
    rintro q ⟨z, p, hx, hy⟩
    exact (congrArg Prod.fst hy).trans ((congrArg π hx).symm)
  obtain ⟨e, hs, ht, hp, hg⟩ := openPartialHomeomorph_of_punctured_product_graph π
    compact_total_continuous.fst U _ hn hbase (printed_common_window_atlas hcover h c).2
  let target := (Homeomorph.setCongr ht).trans
    ((Homeomorph.Set.prod U (univ : Set D.C)).trans
      ((Homeomorph.refl U).prodCongr (Homeomorph.Set.univ D.C)))
  let chart : CompactFamilyChart π U D.C :=
    ⟨((Homeomorph.setCongr hs.symm).trans e.toHomeomorphSourceTarget).trans target,
      fun x ↦ hp x.val (hs.symm ▸ x.property)⟩
  refine ⟨chart, ?_⟩
  intro b g x
  let dx := compactDeck F b.val g x
  have hd : dx.val = printedCompactDeck g x.val := by
    have he := F.deck_fibre g b.val ((F.fibre b.val).symm x)
    rw [Homeomorph.apply_symm_apply] at he
    exact he.symm
  have hx : x.val ∈ e.source := by
    rw [hs]
    change π x.val ∈ U
    rw [show π x.val = b.val from x.property]
    exact b.property
  have hdx : dx.val ∈ e.source := by
    rw [hs]
    change π dx.val ∈ U
    rw [show π dx.val = b.val from dx.property]
    exact b.property
  have hy := e.map_source hx
  have hyU : (e x.val).1 ∈ U := (ht ▸ hy).1
  have hdy : ((e x.val).1, g • (e x.val).2) ∈ e.target :=
    ht.symm ▸ ⟨hyU, mem_univ _⟩
  have hxy := (hg x.val hx (e x.val) hy).mpr rfl
  have hdxy := window_closure_deck hcover h c g hxy
  rw [← hd] at hdxy
  exact congrArg Prod.snd ((hg dx.val hdx _ hdy).mp hdxy)

set_option maxHeartbeats 400000 in
/-- Subdivide each prescribed path class in the equivariant common-window products.
Source: `printed_common_window_atlas` and `lebesgue_number_lemma_of_metric`. -/
public theorem printedCommonWindow_hasWalks_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) :
    HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)) := by
  classical
  let F := printedCommonWindowFamily hcover hmono
  let A := compactDeck F
  choose chart hre using window_chart hcover hmono
  have hstep (x : B) (u v : printedCommonWindow x) (g : PrintedReflectionGroup)
      (y : {z : X // π z = u.val}) :
      ((chart x).fibreCoordinate v).symm ((chart x).fibreCoordinate u (A u.val g y)) =
        A v.val g (((chart x).fibreCoordinate v).symm ((chart x).fibreCoordinate u y)) := by
    apply ((chart x).fibreCoordinate v).injective
    rw [Homeomorph.apply_symm_apply]
    exact (hre x u g y).trans
      ((congrArg (fun z ↦ g • z) (((chart x).fibreCoordinate v).apply_symm_apply
        ((chart x).fibreCoordinate u y))).symm.trans
          (hre x v g (((chart x).fibreCoordinate v).symm ((chart x).fibreCoordinate u y))).symm)
  have join {a b c : B} (w : CompactChartWalk π a b) (v : CompactChartWalk π b c)
      (hw : PreservesDeck A w) (hv : PreservesDeck A v) :
      PreservesDeck A (append w v) := by
    induction w with
    | nil => exact hv
    | step _ _ _ ih =>
      refine ⟨hw.1, ?_⟩
      apply ih <;> first | exact hw.2 | exact hv
  intro b c p
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (fun x : B ↦ (printed_common_window_atlas hcover hmono x).1.preimage p.continuous)
      (fun t _ ↦ mem_iUnion.mpr ⟨p t, MarkedCompactFibreSeam.canonicalPatchParameter (p t),
        Joined.refl _, rfl⟩)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    have subdivide (k : ℕ) (s t : unitInterval) (hst : s ≤ t)
        (width : (t : ℝ) - s ≤ ((1 / 2 : ℝ) ^ n) * 2 ^ k) :
        ∃ w : CompactChartWalk π (p s) (p t),
          pathClass w = Path.Homotopic.Quotient.mk (p.subpath s t) ∧ PreservesDeck A w := by
      induction k generalizing s t with
      | zero =>
        obtain ⟨x, hx⟩ := hball s (mem_univ s)
        let q := p.subpath s t
        have inside (u : unitInterval) : q u ∈ printedCommonWindow x := by
          have hu : q u ∈ range (p.subpath s t) := ⟨u, rfl⟩
          rw [Path.range_subpath_of_le p s t hst] at hu
          obtain ⟨v, hv, hvq⟩ := hu
          rw [← hvq]
          apply hx
          rw [Metric.mem_ball]
          change |(v : ℝ) - (s : ℝ)| < δ
          rw [abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (v : ℝ) from hv.1))]
          rw [pow_zero, mul_one] at width
          exact lt_of_le_of_lt (sub_le_sub_right (show (v : ℝ) ≤ (t : ℝ) from hv.2) (s : ℝ)) (width.trans_lt hn)
        let u : printedCommonWindow x := ⟨p s, q.source ▸ inside 0⟩
        let v : printedCommonWindow x := ⟨p t, q.target ▸ inside 1⟩
        let segment : Path u v :=
          { toFun := fun r ↦ ⟨q r, inside r⟩
            continuous_toFun := q.continuous.subtype_mk _
            source' := Subtype.ext q.source
            target' := Subtype.ext q.target }
        refine ⟨.step (chart x) segment (.nil (p t)), ?_, ⟨hstep x u v, True.intro⟩⟩
        change (Path.Homotopic.Quotient.mk (segment.map continuous_subtype_val)).trans
          (.refl (p t)) = _
        rw [Path.Homotopic.Quotient.trans_refl]
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))
      | succ k ih =>
        let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
        let m := Set.Icc.convexComb s t half
        have hm : (m : ℝ) = ((s : ℝ) + t) / 2 := by
          change (1 - (1 / 2 : ℝ)) * s + (1 / 2 : ℝ) * t = _
          ring
        rw [pow_succ, ← mul_assoc] at width
        obtain ⟨w, hw, hwd⟩ := ih s m (Set.Icc.le_convexComb hst half) (by linarith)
        obtain ⟨v, hv, hvd⟩ := ih m t (Set.Icc.convexComb_le hst half) (by linarith)
        refine ⟨append w v, ?_, join w v hwd hvd⟩
        rw [pathClass_append, hw, hv, Path.Homotopic.mk_subpath_trans_mk_subpath]
    have transport {u v u' v' : B} (hu : u' = u) (hv : v' = v) (q : Path u v)
        (h : ∃ w : CompactChartWalk π u v,
          pathClass w = Path.Homotopic.Quotient.mk q ∧ PreservesDeck A w) :
        ∃ w : CompactChartWalk π u' v',
          pathClass w = Path.Homotopic.Quotient.mk (q.cast hu hv) ∧ PreservesDeck A w := by
      subst u' v'
      exact h
    have whole := subdivide n 0 1 (show (0 : ℝ) ≤ 1 from zero_le_one) (by
      change (1 : ℝ) - 0 ≤ (1 / 2 : ℝ) ^ n * 2 ^ n
      rw [← mul_pow]
      norm_num)
    have result := transport p.source.symm p.target.symm (p.subpath 0 1) whole
    have hp : (p.subpath 0 1).cast p.source.symm p.target.symm = p := by
      apply Path.ext
      funext u
      change p (Set.Icc.convexComb 0 1 u) = p u
      rw [Set.Icc.convexComb_zero_one]
    exact hp ▸ result

end HodgeLean.Foundations.Program.G34Native

#print axioms HodgeLean.Foundations.Program.G34Native.printedCommonWindow_hasWalks_aux
