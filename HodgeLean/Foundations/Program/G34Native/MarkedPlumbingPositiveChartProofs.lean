module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCoversDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPath

import HodgeLean.Foundations.Program.G34Native.PeripheralCircleConstructors
import HodgeLean.Foundations.Program.G34Native.PeripheralLassoClassConjugacy
import HodgeLean.Foundations.Program.G34Native.PeripheralLassoConjugation
import HodgeLean.Foundations.Program.HurwitzPrymRexCoverLocal

public section

noncomputable section
open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

private theorem isolated_track_disk {r : ℕ} (a : unitInterval → Fin r → ℂ)
    (ha : Continuous a) (hi : ∀ u, Function.Injective (a u)) (j : Fin r) :
    ∃ R > 0, ∀ u z, ‖z‖ < R → z ≠ 0 →
      ∀ k, a u j + z ≠ a u k := by
  have hpair (k : {k : Fin r // k ≠ j}) : ∃ d > 0, ∀ u, d ≤ dist (a u j) (a u k) := by
    have hc := ((continuous_apply j).comp ha).dist ((continuous_apply k.val).comp ha)
    obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    exact ⟨_, dist_pos.mpr (fun h ↦ k.property (hi u h.symm)), fun v ↦ hu (Set.mem_univ v)⟩
  choose d hd hle using hpair
  obtain ⟨R, hR, hmin⟩ : ∃ R > 0, ∀ k, R ≤ d k := by
    by_cases h : IsEmpty {k : Fin r // k ≠ j}
    · exact ⟨1, one_pos, fun k ↦ h.elim k⟩
    · rw [not_isEmpty_iff] at h
      letI := h
      obtain ⟨k, hk⟩ := Finite.exists_min d
      exact ⟨d k, hd k, hk⟩
  refine ⟨R, hR, fun u z hz hz₀ k he ↦ ?_⟩
  by_cases hk : k = j
  · subst k
    exact hz₀ (add_left_cancel (he.trans (add_zero _).symm))
  · have hdist := (hmin ⟨k, hk⟩).trans (hle ⟨k, hk⟩ u)
    rw [← he, dist_comm, dist_eq_norm, add_sub_cancel_left] at hdist
    exact (not_lt_of_ge hdist) hz

private abbrev UnitCircle := {z : ℂ // ‖z‖ = 1}

private def affineCircle {P : Set (OnePoint ℂ)} (a w : ℂ)
    (h : ∀ z : UnitCircle, ((a + z.val * w : ℂ) : OnePoint ℂ) ∉ P) :
    C(UnitCircle, ↥Pᶜ) :=
  ⟨fun z ↦ ⟨((a + z.val * w : ℂ) : OnePoint ℂ), h z⟩,
    (OnePoint.continuous_coe.comp
      (continuous_const.add (continuous_subtype_val.mul continuous_const))).subtype_mk _⟩

private def lassoAt {P : Set (OnePoint ℂ)} {y : ↥Pᶜ} {b b' : OnePoint ℂ}
    (h : b = b') (L : PeripheralLasso P y b) : PeripheralLasso P y b' :=
  h ▸ L

private theorem lassoAt_loop {P : Set (OnePoint ℂ)} {y : ↥Pᶜ} {b b' : OnePoint ℂ}
    (h : b = b') (L : PeripheralLasso P y b) :
    (lassoAt h L).loop = L.loop := by
  cases h
  rfl

set_option maxHeartbeats 400000 in
private theorem chart_preserves_along_affine_track {B G : Type} [TopologicalSpace B]
    [Group G] {r : ℕ} {D : B → GaloisCurveCover G r} {b₀ t : B}
    (T : CoverConfigurationTrivialization D b₀) (p : Path b₀ t)
    (a : unitInterval → Fin r → ℂ) (ha : Continuous a)
    (hbranch : ∀ u j, (a u j : OnePoint ℂ) = (D (p u)).branch j)
    (y : (D b₀).puncturedBase) (j : Fin r)
    (L : PeripheralLasso (Set.range (D b₀).branch) y ((D b₀).branch j)) :
    ∃ M : PeripheralLasso (Set.range (D t).branch) (T.move t y) ((D t).branch j),
      FundamentalGroup.fromPath ⟦M.loop⟧ =
        FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ y
          (FundamentalGroup.fromPath ⟦L.loop⟧) := by
  have hi (u : unitInterval) : Function.Injective (a u) := by
    intro k l h
    apply (D (p u)).branch_injective
    rw [← hbranch u k, ← hbranch u l, h]
  obtain ⟨R, hR, hd⟩ := isolated_track_disk a ha hi j
  have havoid (u : unitInterval) (z : ℂ) (hz : ‖z‖ < R) (hz₀ : z ≠ 0) :
      ((a u j + z : ℂ) : OnePoint ℂ) ∉ Set.range (D (p u)).branch := by
    rintro ⟨k, hk⟩
    exact hd u z hz hz₀ k (OnePoint.coe_injective ((hbranch u k).trans hk).symm)
  have hb₀ (k : Fin r) : (a 0 k : OnePoint ℂ) = (D b₀).branch k := by
    simpa only [p.source] using hbranch 0 k
  have hb₁ (k : Fin r) : (a 1 k : OnePoint ℂ) = (D t).branch k := by
    simpa only [p.target] using hbranch 1 k
  let w : ℂ := (R / 2 : ℝ)
  have hw : ‖w‖ < R := by
    rw [show ‖w‖ = R / 2 from by
      dsimp only [w]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hR)]]
    exact half_lt_self hR
  have hw₀ : w ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hR).ne'
  have hz (z : UnitCircle) : ‖z.val * w‖ < R := by
    rw [norm_mul, z.property, one_mul]
    exact hw
  have hz₀ (z : UnitCircle) : z.val * w ≠ 0 := by
    apply mul_ne_zero _ hw₀
    intro he
    have h := z.property
    rw [he, norm_zero] at h
    exact zero_ne_one h
  let c₀ : C(UnitCircle, (D b₀).puncturedBase) :=
    affineCircle (a 0 j) w fun z ↦ by
      simpa only [p.source] using havoid 0 (z.val * w) (hz z) (hz₀ z)
  let c₁ : C(UnitCircle, (D t).puncturedBase) :=
    affineCircle (a 1 j) w fun z ↦ by
      simpa only [p.target] using havoid 1 (z.val * w) (hz z) (hz₀ z)
  let track : C(unitInterval × UnitCircle, PuncturedCoverConfiguration D) :=
    ⟨fun q ↦ ⟨(p q.1, ((a q.1 j + q.2.val * w : ℂ) : OnePoint ℂ)),
        havoid q.1 _ (hz q.2) (hz₀ q.2)⟩,
      (p.continuous.comp continuous_fst |>.prodMk
        (OnePoint.continuous_coe.comp
          (((continuous_apply j).comp (ha.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_snd).mul continuous_const)))).subtype_mk _⟩
  have htrack₀ (z : UnitCircle) : track (0, z) = T.chart (b₀, c₀ z) := by
    rw [T.chart_fibre, T.move_reference]
    exact Subtype.ext (Prod.ext p.source rfl)
  have htrack₁ (z : UnitCircle) : track (1, z) = T.chart (t, (T.move t).symm (c₁ z)) := by
    rw [T.chart_fibre, Homeomorph.apply_symm_apply]
    exact Subtype.ext (Prod.ext p.target rfl)
  let E : C((D b₀).puncturedBase, (D t).puncturedBase) := ⟨T.move t, (T.move t).continuous⟩
  let H : (E.comp c₀).Homotopy c₁ :=
    { toFun := fun q ↦ E (T.chart.symm (track q)).2
      continuous_toFun := E.continuous.comp (continuous_snd.comp
        (T.chart.symm.continuous.comp track.continuous))
      map_zero_left := fun z ↦ by
        change E (T.chart.symm (track (0, z))).2 = E (c₀ z)
        rw [htrack₀, Homeomorph.symm_apply_apply]
      map_one_left := fun z ↦ by
        change T.move t (T.chart.symm (track (1, z))).2 = c₁ z
        rw [htrack₁, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply] }
  let u : UnitCircle := ⟨1, norm_one⟩
  letI : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  letI : PathConnectedSpace (D b₀).puncturedBase :=
    HurwitzPrymRexCover.pathConnectedSpace_compl ℂ (Module.finrank_self ℂ)
      (Set.finite_range (D b₀).branch) y
  letI : PathConnectedSpace (D t).puncturedBase :=
    HurwitzPrymRexCover.pathConnectedSpace_compl ℂ (Module.finrank_self ℂ)
      (Set.finite_range (D t).branch) (E y)
  let k := PathConnectedSpace.somePath y (c₀ u)
  let l := PathConnectedSpace.somePath (E y) (c₁ u)
  obtain ⟨A, hA⟩ := peripheral_affine_circle (Set.range (D b₀).branch) (a 0 j) R
    (fun z h₁ h₂ ↦ by simpa only [p.source] using havoid 0 z h₁ h₂)
    w hw hw₀ k (peripheralUnitTurn.map c₀.continuous) (fun _ ↦ rfl)
  obtain ⟨N, hN⟩ := peripheral_affine_circle (Set.range (D t).branch) (a 1 j) R
    (fun z h₁ h₂ ↦ by simpa only [p.target] using havoid 1 z h₁ h₂)
    w hw hw₀ l (peripheralUnitTurn.map c₁.continuous) (fun _ ↦ rfl)
  have hsource : IsConj (FundamentalGroup.fromPath ⟦A.loop⟧)
      (FundamentalGroup.fromPath ⟦L.loop⟧) := by
    rw [← lassoAt_loop (hb₀ j) A]
    exact peripheral_lassos_isConj (Set.finite_range (D b₀).branch) (lassoAt (hb₀ j) A) L
  have hmap : IsConj
      (FundamentalGroup.map E y (FundamentalGroup.fromPath ⟦A.loop⟧))
      (FundamentalGroup.map E y (FundamentalGroup.fromPath ⟦L.loop⟧)) := by
    obtain ⟨g, hg⟩ := isConj_iff.mp hsource
    let f := FundamentalGroup.map E y
    refine isConj_iff.mpr ⟨f g, ?_⟩
    calc
      f g * f (FundamentalGroup.fromPath ⟦A.loop⟧) * (f g)⁻¹ =
          f (g * FundamentalGroup.fromPath ⟦A.loop⟧ * g⁻¹) :=
        ((map_mul f (g * FundamentalGroup.fromPath ⟦A.loop⟧) g⁻¹).trans
          (congrArg₂ (· * ·) (map_mul f g (FundamentalGroup.fromPath ⟦A.loop⟧))
            (map_inv f g))).symm
      _ = f (FundamentalGroup.fromPath ⟦L.loop⟧) := congrArg (fun z ↦ f z) hg
  have hmove := peripheral_loop_square_conjugacy (k.map E.continuous) l
    (peripheralUnitTurn.map (E.comp c₀).continuous) (peripheralUnitTurn.map c₁.continuous)
    (H.evalAt u) (Path.Homotopic.map_trans_evalAt H peripheralUnitTurn)
  have hmove' : IsConj (FundamentalGroup.map E y (FundamentalGroup.fromPath ⟦A.loop⟧))
      (FundamentalGroup.fromPath ⟦N.loop⟧) := by
    rw [hA, hN]
    change IsConj (FundamentalGroup.fromPath ⟦(k.trans
      ((peripheralUnitTurn.map c₀.continuous).trans k.symm)).map E.continuous⟧) _
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact hmove
  obtain ⟨M, hM⟩ := N.conjugate _ (hmove'.symm.trans hmap)
  exact ⟨lassoAt (hb₁ j) M,
    (congrArg (fun q : Path (E y) (E y) ↦ FundamentalGroup.fromPath ⟦q⟧)
      (lassoAt_loop (hb₁ j) M)).trans hM⟩

set_option maxHeartbeats 400000 in
/-- Retarget the cover-free motion to the actual ordered branches of the selected covers.
Source: `markedPlumbingBaseChart` and `markedPrintedCover_marking`. -/
def MarkedPlumbingPositiveChartProofs.sharedChart (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    {T : CoverConfigurationTrivialization (markedPlumbingSelectedCover e he)
      (markedPlumbingSlitReference e he) // T.PreservesPositiveLassos} := by
  let D := markedPlumbingSelectedCover e he
  let b₀ := markedPlumbingSlitReference e he
  have hc (t : ↥(Slit e)) : (D t).branch = markedPlumbingBaseBranches e t :=
    (markedPrintedCover_marking (markedPlumbingSlitIndex e he t)).2
  let A : BranchConfigurationChart (fun t ↦ (D t).branch) b₀ :=
    (funext hc).symm ▸ markedPlumbingBaseChart e
  let T : CoverConfigurationTrivialization D b₀ :=
    ⟨A.chart, A.move, A.chart_fibre, A.move_reference⟩
  refine ⟨T, fun t y j L ↦ ?_⟩
  let p := markedPlumbingSlitPath e b₀.property t
  let a (u : unitInterval) (j : Fin 20) :=
    MarkedPlumbingAtlasDefs.plumbingPosition (fun i ↦ (p u).val i ^ e i)
      j.val (MarkedPlumbingAtlasDefs.plumbingChain j)
  have ha : Continuous a := continuous_pi fun j ↦
    (MarkedPlumbingAtlasDefs.plumbingPosition_continuous
      j.val (MarkedPlumbingAtlasDefs.plumbingChain j)).comp
      (continuous_pi fun i ↦
        (((continuous_apply i).comp continuous_subtype_val).comp p.continuous).pow (e i))
  exact chart_preserves_along_affine_track T p a ha (fun u k ↦ congrFun (hc (p u)).symm k)
    y j L

private theorem cast_chart_move_val {B : Type} [TopologicalSpace B]
    {a b : B → Fin 20 → OnePoint ℂ} {r t : B}
    (h : a = b) (T : BranchConfigurationChart a r)
    (z : ↥(Set.range (b r))ᶜ) (w : ↥(Set.range (a r))ᶜ) (hw : z.val = w.val) :
    (((h ▸ T : BranchConfigurationChart b r).move t) z).val = (T.move t w).val := by
  cases h
  cases Subtype.ext hw
  rfl

set_option maxHeartbeats 400000 in
/-- The shared chart retargets the base motion while preserving its value on the sphere.
Source: `MarkedPlumbingPositiveChartProofs.sharedChart`. -/
theorem MarkedPlumbingPositiveChartProofs.sharedChart_move_val
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e))
    (y : (markedPlumbingSelectedCover e he (markedPlumbingSlitReference e he)).puncturedBase)
    (w : ↥(Set.range (markedPlumbingBaseBranches e (markedPlumbingSlitReference e he)))ᶜ)
    (hw : y.val = w.val) :
    (((sharedChart e he).val.move t) y).val = ((markedPlumbingBaseChart e).move t w).val := by
  have hc : (fun u ↦ (markedPlumbingSelectedCover e he u).branch) =
      markedPlumbingBaseBranches e :=
    funext fun u ↦ (markedPrintedCover_marking (markedPlumbingSlitIndex e he u)).2
  exact cast_chart_move_val hc.symm (markedPlumbingBaseChart e) y w hw

#print axioms MarkedPlumbingPositiveChartProofs.sharedChart_move_val

set_option maxHeartbeats 400000 in
theorem marked_plumbing_positive_chart_aux (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    ∃ T : CoverConfigurationTrivialization (markedPlumbingSelectedCover e he) (markedPlumbingSlitReference e he),
      T.PreservesPositiveLassos :=
  ⟨(MarkedPlumbingPositiveChartProofs.sharedChart e he).val,
    (MarkedPlumbingPositiveChartProofs.sharedChart e he).property⟩

end HodgeLean.Foundations.Program.G34Native
