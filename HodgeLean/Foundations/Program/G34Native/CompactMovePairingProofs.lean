module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowSphere
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparisonDefs
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Subpath

/-! Bodies of Unit E4 (Route E): `compactMove` preserves the period-marked intersection pairing. The
public statements are in `CompactMovePairing`. The helpers in `CompactMovePairingProofs` are stated over an
arbitrary family of Galois covers and an arbitrary atlas of open charts (perf-practices, "keep the family
abstract"); the printed family enters only in the three `_aux` bodies. -/

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library
open HodgeLean.Foundations.Library.Hurwitz HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.CompactMovePairingProofs

variable {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ} {D : B → GaloisCurveCover G r}

/-- Two homeomorphisms that preserve the period-marked forms compose to one that does.
Source: functoriality `b6m_H1Equiv_trans_aux`. -/
theorem form_trans (Q : ∀ b, LinearMap.BilinForm ℤ (b3_periodLattice ℂ (D b).C))
    {b c d : B} (h₁ : (D b).C ≃ₜ (D c).C) (h₂ : (D c).C ≃ₜ (D d).C)
    (hh₁ : ∀ x y : b6m_H1 (D b).C,
      Q c (CommonPrymVariation.periodMark (D c) (b6m_H1Equiv h₁ x))
          (CommonPrymVariation.periodMark (D c) (b6m_H1Equiv h₁ y)) =
        Q b (CommonPrymVariation.periodMark (D b) x) (CommonPrymVariation.periodMark (D b) y))
    (hh₂ : ∀ x y : b6m_H1 (D c).C,
      Q d (CommonPrymVariation.periodMark (D d) (b6m_H1Equiv h₂ x))
          (CommonPrymVariation.periodMark (D d) (b6m_H1Equiv h₂ y)) =
        Q c (CommonPrymVariation.periodMark (D c) x) (CommonPrymVariation.periodMark (D c) y))
    (x y : b6m_H1 (D b).C) :
    Q d (CommonPrymVariation.periodMark (D d) (b6m_H1Equiv (h₁.trans h₂) x))
        (CommonPrymVariation.periodMark (D d) (b6m_H1Equiv (h₁.trans h₂) y)) =
      Q b (CommonPrymVariation.periodMark (D b) x) (CommonPrymVariation.periodMark (D b) y) := by
  rw [← b6m_H1Equiv_trans_aux, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hh₂, hh₁]

/-- The fibre move of a joined walk, read in the cover fibres, is the composite of the two moves.
Source: `fibreMove_append`. -/
theorem conj_append (F : TopologicalCoverFamily D) {b c d : B}
    (w : CompactChartWalk F.projection b c) (v : CompactChartWalk F.projection c d) :
    ((F.fibre b).trans (fibreMove (append w v))).trans (F.fibre d).symm =
      (((F.fibre b).trans (fibreMove w)).trans (F.fibre c).symm).trans
        (((F.fibre c).trans (fibreMove v)).trans (F.fibre d).symm) := by
  rw [fibreMove_append]
  apply Homeomorph.ext
  intro z
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

/-- Lebesgue subdivision with form-preserving chart steps: every base path class is the class of a chart
walk whose fibre move, read in the cover fibres, preserves the period-marked forms, provided each chart of an
open atlas has form-preserving transitions.
Source: `lebesgue_number_lemma_of_metric`; the subdivision of `printedCommonWindow_hasWalks_aux`
(`PrintedCommonWindowWalksProofs.lean`). -/
theorem exists_formWalk (F : TopologicalCoverFamily D)
    (Q : ∀ b, LinearMap.BilinForm ℤ (b3_periodLattice ℂ (D b).C))
    (W : B → Set B) (hW : ∀ a, IsOpen (W a)) (hmem : ∀ a, a ∈ W a)
    (chart : ∀ a, CompactFamilyChart F.projection (W a) (D a).C)
    (hstep : ∀ a (b₁ b₂ : W a) (x y : b6m_H1 (D b₁.val).C),
      Q b₂.val (CommonPrymVariation.periodMark (D b₂.val)
          (b6m_H1Equiv ((((chart a).fibreCoordinate b₁).symm.trans (F.fibre b₁.val).symm).symm.trans
            (((chart a).fibreCoordinate b₂).symm.trans (F.fibre b₂.val).symm)) x))
        (CommonPrymVariation.periodMark (D b₂.val)
          (b6m_H1Equiv ((((chart a).fibreCoordinate b₁).symm.trans (F.fibre b₁.val).symm).symm.trans
            (((chart a).fibreCoordinate b₂).symm.trans (F.fibre b₂.val).symm)) y)) =
        Q b₁.val (CommonPrymVariation.periodMark (D b₁.val) x)
          (CommonPrymVariation.periodMark (D b₁.val) y))
    {b c : B} (path : Path.Homotopic.Quotient b c) :
    ∃ walk : CompactChartWalk F.projection b c, pathClass walk = path ∧
      ∀ x y : b6m_H1 (D b).C,
        Q c (CommonPrymVariation.periodMark (D c)
            (b6m_H1Equiv (((F.fibre b).trans (fibreMove walk)).trans (F.fibre c).symm) x))
          (CommonPrymVariation.periodMark (D c)
            (b6m_H1Equiv (((F.fibre b).trans (fibreMove walk)).trans (F.fibre c).symm) y)) =
          Q b (CommonPrymVariation.periodMark (D b) x) (CommonPrymVariation.periodMark (D b) y) := by
  induction path using Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (fun a : B ↦ (hW a).preimage p.continuous)
      (fun t _ ↦ mem_iUnion.mpr ⟨p t, hmem (p t)⟩)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    have subdivide (k : ℕ) (s t : unitInterval) (hst : s ≤ t)
        (width : (t : ℝ) - s ≤ ((1 / 2 : ℝ) ^ n) * 2 ^ k) :
        ∃ w : CompactChartWalk F.projection (p s) (p t),
          pathClass w = Path.Homotopic.Quotient.mk (p.subpath s t) ∧
          ∀ x y : b6m_H1 (D (p s)).C,
            Q (p t) (CommonPrymVariation.periodMark (D (p t))
                (b6m_H1Equiv (((F.fibre (p s)).trans (fibreMove w)).trans (F.fibre (p t)).symm) x))
              (CommonPrymVariation.periodMark (D (p t))
                (b6m_H1Equiv (((F.fibre (p s)).trans (fibreMove w)).trans (F.fibre (p t)).symm) y)) =
              Q (p s) (CommonPrymVariation.periodMark (D (p s)) x)
                (CommonPrymVariation.periodMark (D (p s)) y) := by
      induction k generalizing s t with
      | zero =>
        obtain ⟨a, ha⟩ := hball s (mem_univ s)
        let q := p.subpath s t
        have inside (u : unitInterval) : q u ∈ W a := by
          have hu : q u ∈ range (p.subpath s t) := ⟨u, rfl⟩
          rw [Path.range_subpath_of_le p s t hst] at hu
          obtain ⟨v, hv, hvq⟩ := hu
          rw [← hvq]
          apply ha
          rw [Metric.mem_ball]
          change |(v : ℝ) - (s : ℝ)| < δ
          rw [abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (v : ℝ) from hv.1))]
          rw [pow_zero, mul_one] at width
          exact lt_of_le_of_lt (sub_le_sub_right (show (v : ℝ) ≤ (t : ℝ) from hv.2) (s : ℝ))
            (width.trans_lt hn)
        let u : W a := ⟨p s, q.source ▸ inside 0⟩
        let v : W a := ⟨p t, q.target ▸ inside 1⟩
        let segment : Path u v :=
          { toFun := fun r ↦ ⟨q r, inside r⟩
            continuous_toFun := q.continuous.subtype_mk _
            source' := Subtype.ext q.source
            target' := Subtype.ext q.target }
        refine ⟨.step (chart a) segment (.nil (p t)), ?_, ?_⟩
        · change (Path.Homotopic.Quotient.mk (segment.map continuous_subtype_val)).trans
            (.refl (p t)) = _
          rw [Path.Homotopic.Quotient.trans_refl]
          exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))
        · have hconj : ((F.fibre u.val).trans (fibreMove (.step (chart a) segment (.nil v.val)))).trans
              (F.fibre v.val).symm =
              (((chart a).fibreCoordinate u).symm.trans (F.fibre u.val).symm).symm.trans
                (((chart a).fibreCoordinate v).symm.trans (F.fibre v.val).symm) :=
            Homeomorph.ext fun _ ↦ rfl
          intro x y
          change Q v.val (CommonPrymVariation.periodMark (D v.val) (b6m_H1Equiv
              (((F.fibre u.val).trans (fibreMove (.step (chart a) segment (.nil v.val)))).trans
                (F.fibre v.val).symm) x))
            (CommonPrymVariation.periodMark (D v.val) (b6m_H1Equiv
              (((F.fibre u.val).trans (fibreMove (.step (chart a) segment (.nil v.val)))).trans
                (F.fibre v.val).symm) y)) =
            Q u.val (CommonPrymVariation.periodMark (D u.val) x)
              (CommonPrymVariation.periodMark (D u.val) y)
          rw [hconj]
          exact hstep a u v x y
      | succ k ih =>
        let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
        let m := Set.Icc.convexComb s t half
        have hm : (m : ℝ) = ((s : ℝ) + t) / 2 := by
          change (1 - (1 / 2 : ℝ)) * s + (1 / 2 : ℝ) * t = _
          ring
        rw [pow_succ, ← mul_assoc] at width
        obtain ⟨w, hw, hwf⟩ := ih s m (Set.Icc.le_convexComb hst half) (by linarith)
        obtain ⟨v, hv, hvf⟩ := ih m t (Set.Icc.convexComb_le hst half) (by linarith)
        refine ⟨append w v, ?_, ?_⟩
        · rw [pathClass_append, hw, hv, Path.Homotopic.mk_subpath_trans_mk_subpath]
        · intro x y
          rw [conj_append]
          exact form_trans Q _ _ hwf hvf x y
    have transport {u v u' v' : B} (hu : u' = u) (hv : v' = v) (q : Path u v)
        (h : ∃ w : CompactChartWalk F.projection u v,
          pathClass w = Path.Homotopic.Quotient.mk q ∧
          ∀ x y : b6m_H1 (D u).C,
            Q v (CommonPrymVariation.periodMark (D v)
                (b6m_H1Equiv (((F.fibre u).trans (fibreMove w)).trans (F.fibre v).symm) x))
              (CommonPrymVariation.periodMark (D v)
                (b6m_H1Equiv (((F.fibre u).trans (fibreMove w)).trans (F.fibre v).symm) y)) =
              Q u (CommonPrymVariation.periodMark (D u) x) (CommonPrymVariation.periodMark (D u) y)) :
        ∃ w : CompactChartWalk F.projection u' v',
          pathClass w = Path.Homotopic.Quotient.mk (q.cast hu hv) ∧
          ∀ x y : b6m_H1 (D u').C,
            Q v' (CommonPrymVariation.periodMark (D v')
                (b6m_H1Equiv (((F.fibre u').trans (fibreMove w)).trans (F.fibre v').symm) x))
              (CommonPrymVariation.periodMark (D v')
                (b6m_H1Equiv (((F.fibre u').trans (fibreMove w)).trans (F.fibre v').symm) y)) =
              Q u' (CommonPrymVariation.periodMark (D u') x)
                (CommonPrymVariation.periodMark (D u') y) := by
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

/-- Over an open atlas with form-preserving chart transitions, the fibre move of any selected walk
preserves the period-marked forms: the selected walk and a form-preserving walk of the same class induce the
same map on `H₁`.
Source: `chartWalk_homotopy_invariant` (`CompactChartContinuation.lean:19`) and `exists_formWalk`. -/
theorem selected_form (F : TopologicalCoverFamily D)
    (Q : ∀ b, LinearMap.BilinForm ℤ (b3_periodLattice ℂ (D b).C))
    (W : B → Set B) (hW : ∀ a, IsOpen (W a)) (hmem : ∀ a, a ∈ W a)
    (chart : ∀ a, CompactFamilyChart F.projection (W a) (D a).C)
    (hstep : ∀ a (b₁ b₂ : W a) (x y : b6m_H1 (D b₁.val).C),
      Q b₂.val (CommonPrymVariation.periodMark (D b₂.val)
          (b6m_H1Equiv ((((chart a).fibreCoordinate b₁).symm.trans (F.fibre b₁.val).symm).symm.trans
            (((chart a).fibreCoordinate b₂).symm.trans (F.fibre b₂.val).symm)) x))
        (CommonPrymVariation.periodMark (D b₂.val)
          (b6m_H1Equiv ((((chart a).fibreCoordinate b₁).symm.trans (F.fibre b₁.val).symm).symm.trans
            (((chart a).fibreCoordinate b₂).symm.trans (F.fibre b₂.val).symm)) y)) =
        Q b₁.val (CommonPrymVariation.periodMark (D b₁.val) x)
          (CommonPrymVariation.periodMark (D b₁.val) y))
    {A : Type} {act : ∀ b, A → {x : F.Total // F.projection x = b} → {x : F.Total // F.projection x = b}}
    (walks : HasWalks act) {b c : B} (path : Path.Homotopic.Quotient b c) (x y : b6m_H1 (D b).C) :
    Q c (CommonPrymVariation.periodMark (D c)
        (b6m_H1Equiv (((F.fibre b).trans (fibreMove (selectedWalk walks path))).trans (F.fibre c).symm) x))
      (CommonPrymVariation.periodMark (D c)
        (b6m_H1Equiv (((F.fibre b).trans (fibreMove (selectedWalk walks path))).trans
          (F.fibre c).symm) y)) =
      Q b (CommonPrymVariation.periodMark (D b) x) (CommonPrymVariation.periodMark (D b) y) := by
  obtain ⟨w, hw, hgood⟩ := exists_formWalk F Q W hW hmem chart hstep path
  have products : HasOpenProducts F.projection := fun a ↦
    ⟨W a, (D a).C, inferInstance, inferInstance, hW a, hmem a, ⟨chart a⟩⟩
  have hH : b6m_H1Equiv (fibreMove (selectedWalk walks path)) = b6m_H1Equiv (fibreMove w) :=
    chartWalk_homotopy_invariant products _ w ((selectedWalk_path walks path).trans hw.symm)
  have hconj : b6m_H1Equiv (((F.fibre b).trans (fibreMove (selectedWalk walks path))).trans
      (F.fibre c).symm) = b6m_H1Equiv (((F.fibre b).trans (fibreMove w)).trans (F.fibre c).symm) := by
    rw [← b6m_H1Equiv_trans_aux, ← b6m_H1Equiv_trans_aux, hH, b6m_H1Equiv_trans_aux,
      b6m_H1Equiv_trans_aux]
  rw [hconj]
  exact hgood x y

/-- For any continuing family of Galois covers, a move that preserves the period-marked forms on `H₁` gives a
period transport of `CommonPrymVariation.lattice` that preserves the forms.
Source: `CommonPrymVariation.lattice` (`CommonPrymVariationDefs.lean:33`; its transport is
`periodMark ∘ b6m_H1Equiv move ∘ periodMark⁻¹` by `rfl`). -/
theorem lattice_flat_of_pairing (D : B → GaloisCurveCover G r)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (Q : ∀ b, LinearMap.BilinForm ℤ (b3_periodLattice ℂ (D b).C))
    (hpair : ∀ {b c} (path : Path.Homotopic.Quotient b c) (x y : b6m_H1 (D b).C),
      Q c (CommonPrymVariation.periodMark (D c) (b6m_H1Equiv (move path) x))
          (CommonPrymVariation.periodMark (D c) (b6m_H1Equiv (move path) y)) =
        Q b (CommonPrymVariation.periodMark (D b) x) (CommonPrymVariation.periodMark (D b) y)) :
    ∀ (b b' : B) (γ : Path.Homotopic.Quotient b b')
      (x y : (CommonPrymVariation.lattice D (@move) hid (@hcomp)).fiber b),
      Q b' ((CommonPrymVariation.lattice D (@move) hid (@hcomp)).transport γ x)
          ((CommonPrymVariation.lattice D (@move) hid (@hcomp)).transport γ y) = Q b x y := by
  intro b b' γ x y
  have h := hpair γ ((CommonPrymVariation.periodMark (D b)).symm x)
    ((CommonPrymVariation.periodMark (D b)).symm y)
  have ex : CommonPrymVariation.periodMark (D b) ((CommonPrymVariation.periodMark (D b)).symm x) = x :=
    (CommonPrymVariation.periodMark (D b)).apply_symm_apply x
  have ey : CommonPrymVariation.periodMark (D b) ((CommonPrymVariation.periodMark (D b)).symm y) = y :=
    (CommonPrymVariation.periodMark (D b)).apply_symm_apply y
  exact h.trans (congrArg₂ (fun u v ↦ Q b u v) ex ey)

end HodgeLean.Foundations.Program.G34Native.CompactMovePairingProofs

namespace HodgeLean.Foundations.Program.G34Native.CompactMovePairing

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily printedCommonWindow)
open MarkedFullBaseGlobalSheet (centreCover)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

set_option maxHeartbeats 400000 in
/-- Every base path class is the class of a walk of common-window sphere charts whose fibre move preserves
the period-marked forms. -/
theorem printedCommonWindow_exists_formWalk_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) {b c : boundary_punctured 17}
    (path : Path.Homotopic.Quotient b c) :
    ∃ walk : CompactChartWalk (printedCommonWindowFamily hcover hmono).projection b c,
      pathClass walk = path ∧
      ∀ x y : b6m_H1 (centreCover b).C,
        CommonPrymVariation.form fullBaseIndex c
            (CommonPrymVariation.periodMark (centreCover c)
              (b6m_H1Equiv ((((printedCommonWindowFamily hcover hmono).fibre b).trans
                (fibreMove walk)).trans ((printedCommonWindowFamily hcover hmono).fibre c).symm) x))
            (CommonPrymVariation.periodMark (centreCover c)
              (b6m_H1Equiv ((((printedCommonWindowFamily hcover hmono).fibre b).trans
                (fibreMove walk)).trans ((printedCommonWindowFamily hcover hmono).fibre c).symm) y)) =
          CommonPrymVariation.form fullBaseIndex b
            (CommonPrymVariation.periodMark (centreCover b) x)
            (CommonPrymVariation.periodMark (centreCover b) y) := by
  choose chart hchart using MarkedCompactTotal.printedCommonWindow_chartStep_form hcover hmono
  exact CompactMovePairingProofs.exists_formWalk (printedCommonWindowFamily hcover hmono)
    (CommonPrymVariation.form fullBaseIndex) printedCommonWindow
    (fun a ↦ (MarkedCompactTotal.printed_common_window_atlas hcover hmono a).1)
    (fun a ↦ ⟨MarkedCompactTotal.MarkedCompactFibreSeam.canonicalPatchParameter a, Joined.refl _, rfl⟩)
    chart hchart path

set_option maxHeartbeats 400000 in
/-- The compact move along any path class preserves the period-marked forms. -/
theorem compactMove_pairing_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c)
    (x y : b6m_H1 (centreCover b).C) :
    CommonPrymVariation.form fullBaseIndex c
        (CommonPrymVariation.periodMark (centreCover c)
          (b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) x))
        (CommonPrymVariation.periodMark (centreCover c)
          (b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) y)) =
      CommonPrymVariation.form fullBaseIndex b
        (CommonPrymVariation.periodMark (centreCover b) x)
        (CommonPrymVariation.periodMark (centreCover b) y) := by
  choose chart hchart using MarkedCompactTotal.printedCommonWindow_chartStep_form hcover hmono
  have h := CompactMovePairingProofs.selected_form (printedCommonWindowFamily hcover hmono)
    (CommonPrymVariation.form fullBaseIndex) printedCommonWindow
    (fun a ↦ (MarkedCompactTotal.printed_common_window_atlas hcover hmono a).1)
    (fun a ↦ ⟨MarkedCompactTotal.MarkedCompactFibreSeam.canonicalPatchParameter a, Joined.refl _, rfl⟩)
    chart hchart walks path x y
  unfold compactMove
  exact h

set_option maxHeartbeats 400000 in
/-- The full-base period transport preserves the ambient form, in the form of the `hflat` binder of
`full_base_ambient_polarization_of_holomorphic_and_flat`. -/
theorem compactMove_flat_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    ∀ (b b' : boundary_punctured 17) (γ : Path.Homotopic.Quotient b b')
      (x y : (fullBasePeriods hcover hmono walks).fiber b),
      CommonPrymVariation.form fullBaseIndex b'
          ((fullBasePeriods hcover hmono walks).transport γ x)
          ((fullBasePeriods hcover hmono walks).transport γ y) =
        CommonPrymVariation.form fullBaseIndex b x y := by
  exact CompactMovePairingProofs.lattice_flat_of_pairing centreCover
    (@compactMove (printedCommonWindowFamily hcover hmono) walks)
    (compactMove_continuation_laws (printedCommonWindowFamily hcover hmono) walks).1
    (fun p q z ↦ (compactMove_continuation_laws (printedCommonWindowFamily hcover hmono) walks).2.1 p q z)
    (CommonPrymVariation.form fullBaseIndex)
    (fun path x y ↦ compactMove_pairing_aux hcover hmono walks path x y)

end HodgeLean.Foundations.Program.G34Native.CompactMovePairing
