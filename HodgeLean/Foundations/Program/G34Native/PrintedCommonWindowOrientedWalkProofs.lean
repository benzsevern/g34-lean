module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.OrientedTentLift
public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowSphere

import HodgeLean.Foundations.Program.G34Native.CompactMovePairingProofs
import HodgeLean.Foundations.Program.CurveJacobianAElliptic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Subpath

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowOrientedWalk

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover)
open MarkedFullBaseMatchedCrossings (IsOrientedC1)

open Set Topology Manifold
open scoped Manifold ContDiff
open HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Foundations.Library.Families

set_option maxHeartbeats 400000 in
private theorem oriented_trans {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [ChartedSpace ℂ A] [ChartedSpace ℂ B] [ChartedSpace ℂ C]
    (e : A ≃ₜ B) (f : B ≃ₜ C) (he : IsOrientedC1 e) (hf : IsOrientedC1 f) :
    IsOrientedC1 (e.trans f) := by
  refine ⟨hf.1.comp he.1, fun x u v ↦ ?_⟩
  have h := mfderiv_comp x
    (hf.1.mdifferentiableAt one_ne_zero : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (e x))
    (he.1.mdifferentiableAt one_ne_zero : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x)
  change SignType.sign (b3_orient ℂ
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ e) x u)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ e) x v)) = _
  rw [h]
  exact (hf.2 (e x) _ _).trans (he.2 x u v)

set_option maxHeartbeats 400000 in
private theorem oriented_symm {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace ℂ A] [ChartedSpace ℂ B] (e : A ≃ₜ B) (he : IsOrientedC1 e) :
    IsOrientedC1 e.symm := by
  let I := 𝓘(ℝ, ℂ)
  have hs : ContMDiff I I 1 e.symm := by
    intro y
    let x := e.symm y
    let c := chartAt ℂ x
    let d := chartAt ℂ y
    let E := (c.symm.trans e.toOpenPartialHomeomorph).trans d
    have hxy : e x = y := e.apply_symm_apply y
    have hx : x ∈ c.source := mem_chart_source ℂ x
    have hy : y ∈ d.source := mem_chart_source ℂ y
    have hcx : c x ∈ E.source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
      refine ⟨⟨c.map_source hx, Set.mem_univ _⟩, ?_⟩
      change e (c.symm (c x)) ∈ d.source
      rw [c.left_inv hx, hxy]
      exact hy
    have hE : E (c x) = d y := by
      change d (e (c.symm (c x))) = d y
      rw [c.left_inv hx, hxy]
    have hdy : d y ∈ E.target := hE ▸ E.map_source hcx
    have hEx : E.symm (d y) = c x := hE ▸ E.left_inv hcx
    let L : ℂ →L[ℝ] ℂ := mfderiv I I e x
    have hker : L.toLinearMap.ker = ⊥ := by
      apply eq_bot_iff.mpr
      intro u hu
      change u = 0
      have hu₀ : L u = 0 := hu
      have hor := he.2 x u (Complex.I • u)
      change SignType.sign (b3_orient ℂ (L u) (L (Complex.I • u))) = _ at hor
      rw [hu₀] at hor
      have hz : b3_orient ℂ 0 (L (Complex.I • u)) = 0 := by simp [b3_orient]
      rw [hz, sign_zero] at hor
      by_contra hne
      have hp := sign_pos (b3A_orient_I u hne)
      rw [hp] at hor
      exact (by decide : (0 : SignType) ≠ 1) hor
    have hL : Function.Injective L := LinearMap.ker_eq_bot.mp hker
    let L' : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
    have hfd : HasFDerivAt (E : ℂ → ℂ) (L' : ℂ →L[ℝ] ℂ) (c x) := by
      have h := ((he.1 x).mdifferentiableAt one_ne_zero).hasMFDerivAt.2
      simp only [writtenInExtChartAt, hxy, mfld_simps, hasFDerivWithinAt_univ] at h
      change HasFDerivAt (d ∘ e ∘ c.symm) (L' : ℂ →L[ℝ] ℂ) (c x)
      convert h using 1
      apply ContinuousLinearMap.ext
      intro u
      rfl
    have hcd : ContDiffAt ℝ 1 (E : ℂ → ℂ) (c x) := by
      have h := (contMDiffAt_iff.mp (he.1 x)).2
      change ContDiffAt ℝ 1 (d ∘ e ∘ c.symm) (c x)
      simpa only [hxy, mfld_simps, contDiffWithinAt_univ] using h
    have hinv : ContDiffAt ℝ 1 (E.symm : ℂ → ℂ) (d y) := by
      apply E.contDiffAt_symm hdy (f₀' := L')
      · rw [hEx]
        exact hfd
      · rw [hEx]
        exact hcd
    change ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm y
    apply contMDiffAt_iff.mpr
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    simpa only [E, c, d, x, OpenPartialHomeomorph.coe_trans_symm, Function.comp_assoc,
      mfld_simps, contDiffWithinAt_univ] using hinv
  refine ⟨hs, fun y u v ↦ ?_⟩
  have hd := mfderiv_comp y
    (he.1.mdifferentiableAt one_ne_zero : MDifferentiableAt I I e (e.symm y))
    (hs.mdifferentiableAt one_ne_zero : MDifferentiableAt I I e.symm y)
  have hid : (e : A → B) ∘ e.symm = id := funext e.apply_symm_apply
  rw [hid, mfderiv_id] at hd
  have apply_law (a : ℂ) :
      mfderiv I I e (e.symm y) (mfderiv I I e.symm y a) = a :=
    (congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L a) hd).symm
  have h := he.2 (e.symm y) (mfderiv I I e.symm y u) (mfderiv I I e.symm y v)
  rw [apply_law u, apply_law v] at h
  exact h.symm

private theorem representative_trans {A B C : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [ChartedSpace ℂ A] [ChartedSpace ℂ B] [ChartedSpace ℂ C]
    (e E : A ≃ₜ B) (f F : B ≃ₜ C)
    (he : b6m_H1Equiv E = b6m_H1Equiv e) (hf : b6m_H1Equiv F = b6m_H1Equiv f)
    (hE : IsOrientedC1 E) (hF : IsOrientedC1 F) :
    b6m_H1Equiv (E.trans F) = b6m_H1Equiv (e.trans f) ∧ IsOrientedC1 (E.trans F) := by
  refine ⟨?_, oriented_trans E F hE hF⟩
  rw [← b6m_H1Equiv_trans_aux, ← b6m_H1Equiv_trans_aux, he, hf]


open MarkedCompactTotal (printedCommonWindow)
open MarkedFullBaseChart (position)
open MarkedFullBaseGlobalSheet (radius)

private def HasOrientedRepresentative {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace ℂ A] [ChartedSpace ℂ B] (e : A ≃ₜ B) : Prop :=
  ∃ E : A ≃ₜ B, b6m_H1Equiv E = b6m_H1Equiv e ∧ IsOrientedC1 E

-- The dyadic subdivision of E4a, carrying a representative at each concatenation.
set_option maxHeartbeats 400000 in
private theorem exists_orientedWalk
    {B G : Type} [MetricSpace B] [Group G] {r : ℕ} {D : B → GaloisCurveCover G r}
    (F : TopologicalCoverFamily D)
    (W : B → Set B) (hW : ∀ a, IsOpen (W a)) (hmem : ∀ a, a ∈ W a)
    (chart : ∀ a, CompactFamilyChart F.projection (W a) (D a).C)
    (hstep : ∀ a (b₁ b₂ : W a),
      HasOrientedRepresentative ((((chart a).fibreCoordinate b₁).symm.trans (F.fibre b₁.val).symm).symm.trans
        (((chart a).fibreCoordinate b₂).symm.trans (F.fibre b₂.val).symm)))
    {b c : B} (path : Path.Homotopic.Quotient b c) :
    ∃ w : CompactChartWalk F.projection b c, pathClass w = path ∧
      HasOrientedRepresentative (((F.fibre b).trans (fibreMove w)).trans (F.fibre c).symm) := by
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
          HasOrientedRepresentative (((F.fibre (p s)).trans (fibreMove w)).trans (F.fibre (p t)).symm) := by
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
          rw [hconj]
          exact hstep a u v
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
        · rw [CompactMovePairingProofs.conj_append]
          obtain ⟨E, hE, hoE⟩ := hwf
          obtain ⟨F', hF', hoF'⟩ := hvf
          exact ⟨E.trans F', representative_trans _ E _ F' hE hF' hoE hoF'⟩
    have transport {u v u' v' : B} (hu : u' = u) (hv : v' = v) (q : Path u v)
        (h : ∃ w : CompactChartWalk F.projection u v,
          pathClass w = Path.Homotopic.Quotient.mk q ∧
          HasOrientedRepresentative (((F.fibre u).trans (fibreMove w)).trans (F.fibre v).symm)) :
        ∃ w : CompactChartWalk F.projection u' v',
          pathClass w = Path.Homotopic.Quotient.mk (q.cast hu hv) ∧
          HasOrientedRepresentative (((F.fibre u').trans (fibreMove w)).trans (F.fibre v').symm) := by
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

set_option maxHeartbeats 400000 in
theorem compactMove_exists_orientedRepresentative_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c) :
    ∃ e : (centreCover b).C ≃ₜ (centreCover c).C,
      b6m_H1Equiv e = b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) ∧
        IsOrientedC1 e := by
  let F := printedCommonWindowFamily hcover hmono
  let W := printedCommonWindow
  choose chart hchart using MarkedCompactTotal.printedCommonWindow_sphereChart hcover hmono
  have hW (a : boundary_punctured 17) : IsOpen (W a) :=
    (MarkedCompactTotal.printed_common_window_atlas hcover hmono a).1
  have hmem (a : boundary_punctured 17) : a ∈ W a :=
    ⟨MarkedCompactTotal.MarkedCompactFibreSeam.canonicalPatchParameter a, Joined.refl _, rfl⟩
  have hstep (a : boundary_punctured 17) (u v : W a) :
      HasOrientedRepresentative ((((chart a).fibreCoordinate u).symm.trans (F.fibre u.val).symm).symm.trans
        (((chart a).fibreCoordinate v).symm.trans (F.fibre v.val).symm)) := by
    let κ (t : W a) := ((chart a).fibreCoordinate t).symm.trans (F.fibre t.val).symm
    have hκ (t : W a) : HasOrientedRepresentative (κ t) :=
      OrientedTentLift.orientedC1_representative_of_tentLift a t.val
        (MarkedCompactTotal.printedCommonWindow_displacement a t.val t.property) (κ t) (hchart a t)
    obtain ⟨E, hE, hoE⟩ := hκ u
    obtain ⟨F', hF', hoF'⟩ := hκ v
    have hi : b6m_H1Equiv E.symm = b6m_H1Equiv (κ u).symm := by
      rw [← b6m_H1Equiv_symm_aux, ← b6m_H1Equiv_symm_aux, hE]
    exact ⟨E.symm.trans F', representative_trans _ _ _ _ hi hF' (oriented_symm E hoE) hoF'⟩
  obtain ⟨w, hw, E, hE, hoE⟩ := exists_orientedWalk F W hW hmem chart hstep path
  have products : HasOpenProducts F.projection := fun a ↦
    ⟨W a, (centreCover a).C, inferInstance, inferInstance, hW a, hmem a, ⟨chart a⟩⟩
  have hH : b6m_H1Equiv (fibreMove w) = b6m_H1Equiv (fibreMove (selectedWalk walks path)) :=
    chartWalk_homotopy_invariant products w _ (hw.trans (selectedWalk_path walks path).symm)
  refine ⟨E, hE.trans ?_, hoE⟩
  change b6m_H1Equiv (((F.fibre b).trans (fibreMove w)).trans (F.fibre c).symm) =
    b6m_H1Equiv (((F.fibre b).trans (fibreMove (selectedWalk walks path))).trans (F.fibre c).symm)
  rw [← b6m_H1Equiv_trans_aux, ← b6m_H1Equiv_trans_aux, hH, b6m_H1Equiv_trans_aux,
    b6m_H1Equiv_trans_aux]

#print axioms compactMove_exists_orientedRepresentative_aux

end HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowOrientedWalk
