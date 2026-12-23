module
-- shake: keep-all

public import HodgeLean.Foundations.Program.AtlasPeriodTransportDefs
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Subpath

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native (GaloisCurveCover curvePeriodContinuation)
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.AtlasPeriodTransport

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]

-- Route: the subdivision in `chartPathTransportGraph_exists_aux`
-- (`CompactChartContinuationProofs.lean:87`).
theorem atlasWalk_exists_aux {π : X → B} {S : Set B} (A : ChartAtlas π S) {b c : B}
    (γ : Path b c) (hγ : ∀ t, γ t ∈ S) :
    ∃ w : AtlasWalk A b c, pathClass w.toWalk = Path.Homotopic.Quotient.mk γ := by
  classical
  have toWalk_append : ∀ {u v z : B} (w₁ : AtlasWalk A u v) (w₂ : AtlasWalk A v z),
      (w₁.append w₂).toWalk = append w₁.toWalk w₂.toWalk := by
    intro u v z w₁ w₂
    induction w₁ with
    | nil _ => rfl
    | step a segment tail ih =>
      change CompactChartWalk.step (A.chart a) segment (tail.append w₂).toWalk = _
      rw [ih]
      rfl
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun t : unitInterval ↦ (A.isOpen_dom ⟨γ t, hγ t⟩).preimage γ.continuous)
    (fun t _ ↦ Set.mem_iUnion.mpr ⟨t, A.mem_dom ⟨γ t, hγ t⟩⟩)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have subdivide (k : ℕ) (s t : unitInterval) (hst : s ≤ t)
      (width : (t : ℝ) - s ≤ ((1 / 2 : ℝ) ^ n) * 2 ^ k) :
      ∃ w : AtlasWalk A (γ s) (γ t),
        pathClass w.toWalk = Path.Homotopic.Quotient.mk (γ.subpath s t) := by
    induction k generalizing s t with
    | zero =>
      obtain ⟨x, hx⟩ := hball s (Set.mem_univ s)
      let a : S := ⟨γ x, hγ x⟩
      let q := γ.subpath s t
      have inside (u : unitInterval) : q u ∈ A.dom a := by
        have hu : q u ∈ Set.range (γ.subpath s t) := ⟨u, rfl⟩
        rw [Path.range_subpath_of_le γ s t hst] at hu
        obtain ⟨v, hv, hvq⟩ := hu
        rw [← hvq]
        apply hx
        rw [Metric.mem_ball]
        change |(v : ℝ) - (s : ℝ)| < δ
        rw [abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (v : ℝ) from hv.1))]
        rw [pow_zero, mul_one] at width
        exact lt_of_le_of_lt (sub_le_sub_right (show (v : ℝ) ≤ (t : ℝ) from hv.2) (s : ℝ))
          (width.trans_lt hn)
      let u : A.dom a := ⟨γ s, q.source ▸ inside 0⟩
      let v : A.dom a := ⟨γ t, q.target ▸ inside 1⟩
      let segment : Path u v :=
        { toFun := fun r ↦ ⟨q r, inside r⟩
          continuous_toFun := q.continuous.subtype_mk _
          source' := Subtype.ext q.source
          target' := Subtype.ext q.target }
      refine ⟨.step a segment (.nil (γ t)), ?_⟩
      change (Path.Homotopic.Quotient.mk (segment.map continuous_subtype_val)).trans
        (.refl (γ t)) = _
      rw [Path.Homotopic.Quotient.trans_refl]
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))
    | succ k ih =>
      let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
      let m := Set.Icc.convexComb s t half
      have hm : (m : ℝ) = ((s : ℝ) + t) / 2 := by
        change (1 - (1 / 2 : ℝ)) * s + (1 / 2 : ℝ) * t = _
        ring
      rw [pow_succ, ← mul_assoc] at width
      obtain ⟨w, hw⟩ := ih s m (Set.Icc.le_convexComb hst half) (by linarith)
      obtain ⟨v, hv⟩ := ih m t (Set.Icc.convexComb_le hst half) (by linarith)
      refine ⟨w.append v, ?_⟩
      rw [toWalk_append, pathClass_append, hw, hv, Path.Homotopic.mk_subpath_trans_mk_subpath]
  have transport {u v u' v' : B} (hu : u' = u) (hv : v' = v) (q : Path u v)
      (h : ∃ w : AtlasWalk A u v, pathClass w.toWalk = Path.Homotopic.Quotient.mk q) :
      ∃ w : AtlasWalk A u' v',
        pathClass w.toWalk = Path.Homotopic.Quotient.mk (q.cast hu hv) := by
    subst u' v'
    exact h
  have whole := subdivide n 0 1 (show (0 : ℝ) ≤ 1 from zero_le_one) (by
    change (1 : ℝ) - 0 ≤ (1 / 2 : ℝ) ^ n * 2 ^ n
    rw [← mul_pow]
    norm_num)
  have result := transport γ.source.symm γ.target.symm (γ.subpath 0 1) whole
  have hp : (γ.subpath 0 1).cast γ.source.symm γ.target.symm = γ := by
    apply Path.ext
    funext u
    change γ (Set.Icc.convexComb 0 1 u) = γ u
    rw [Set.Icc.convexComb_zero_one]
  exact hp ▸ result

theorem curvePeriodContinuation_transport_eq_atlas_aux
    {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hmove : IsChartWalkMove D e (@move)) (products : HasOpenProducts π)
    {S : Set B} (A : ChartAtlas π S) {b c : B} (p : Path.Homotopic.Quotient b c)
    (w : AtlasWalk A b c) (hw : pathClass w.toWalk = p) (x : b3_periodLattice ℂ (D b).C) :
    (curvePeriodContinuation D P (@move) hid (@hcomp)).transport p x = atlasTransport D e P w x := by
  obtain ⟨w₀, hw₀, hm⟩ := hmove p
  have hh := chartWalk_homotopy_invariant products w₀ w.toWalk (hw₀.trans hw.symm)
  have hH : b6m_H1Equiv (walkMove D e w₀) = b6m_H1Equiv (walkMove D e w.toWalk) := by
    simp only [walkMove, ← b6m_H1Equiv_trans_aux, hh]
  change P c (b6m_H1Equiv (move p) ((P b).symm x)) =
    P c (b6m_H1Equiv (walkMove D e w.toWalk) ((P b).symm x))
  rw [hm, hH]

end HodgeLean.Foundations.Program.AtlasPeriodTransport
