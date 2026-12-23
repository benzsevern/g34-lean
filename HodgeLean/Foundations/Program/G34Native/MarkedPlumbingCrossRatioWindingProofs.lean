module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransportDefs
public import HodgeLean.Foundations.Library.AlgebraicTopology.NonzeroWinding

/-! Proofs of the logarithmic lift and winding character for the labelled plumbing braids. -/

@[expose] public section

noncomputable section
open Topology

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadoutProofs

/-- The phase `exp(2πi t)` of a positive plumbing turn.
Source: G34 v1.5, Lemma 8.2 and Appendix A. -/
def turnPhase (t : unitInterval) : ℂ :=
  Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)

/-- The affine positions of the twenty labels along the positive turn about interval `k`.
Source: G34 v1.5, Lemma 8.2 and Appendix A. -/
def turnPos (k : Fin 17) (t : unitInterval) (i : Fin 20) : ℂ :=
  if k ∈ MarkedPlumbingAtlasDefs.plumbingChain i then
    MarkedPlumbingAtlasDefs.plumbingCenter k +
      ((i.val : ℂ) - MarkedPlumbingAtlasDefs.plumbingCenter k) * turnPhase t
  else (i.val : ℂ)

/-- Twice the signed offset of label `i` from the centre of interval `k`. -/
def turnOffset (k : Fin 17) (i : Fin 20) : ℤ :=
  2 * (i.val : ℤ) - MarkedPlumbingAtlasDefs.plumbingLeft k -
    MarkedPlumbingAtlasDefs.plumbingRight k + 2

/-- The pair `x, y` has a controlled difference along the turn about `k`: both labels turn,
neither does, or the turning one is strictly closer to the centre. -/
def pairOK (k : Fin 17) (x y : Fin 20) : Prop :=
  x ≠ y ∧ ((k ∈ MarkedPlumbingAtlasDefs.plumbingChain x ∧
      k ∈ MarkedPlumbingAtlasDefs.plumbingChain y) ∨
    (k ∉ MarkedPlumbingAtlasDefs.plumbingChain x ∧
      k ∉ MarkedPlumbingAtlasDefs.plumbingChain y) ∨
    (k ∈ MarkedPlumbingAtlasDefs.plumbingChain x ∧
      k ∉ MarkedPlumbingAtlasDefs.plumbingChain y ∧
      (turnOffset k x).natAbs < (turnOffset k y).natAbs) ∨
    (k ∉ MarkedPlumbingAtlasDefs.plumbingChain x ∧
      k ∈ MarkedPlumbingAtlasDefs.plumbingChain y ∧
      (turnOffset k y).natAbs < (turnOffset k x).natAbs))

instance pairOK_decidable (k : Fin 17) (x y : Fin 20) : Decidable (pairOK k x y) := by
  unfold pairOK
  infer_instance

/-- The winding of `z_x - z_y` along the turn about `k`. -/
def pairN (k : Fin 17) (x y : Fin 20) : ℤ :=
  if k ∈ MarkedPlumbingAtlasDefs.plumbingChain x ∧ k ∈ MarkedPlumbingAtlasDefs.plumbingChain y
  then 1 else 0

theorem plumbing_pair_table : ∀ j k : Fin 17,
    pairOK k (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 19))
        (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j + 19)) ∧
      pairOK k (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 18))
        (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j)) ∧
      pairOK k (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 19))
        (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j)) ∧
      pairOK k (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 18))
        (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j + 19)) ∧
      pairN k (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 19))
          (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j + 19)) +
        pairN k (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 18))
          (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j)) -
        pairN k (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 19))
          (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j)) -
        pairN k (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 18))
          (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j + 19)) =
        if j = k then 1 else 0 := by
  decide +kernel

theorem turnPhase_zero : turnPhase 0 = 1 := by
  simp [turnPhase]

theorem turnPhase_one : turnPhase 1 = 1 := by
  simp [turnPhase, Complex.exp_two_pi_mul_I]

theorem continuous_turnPhase : Continuous turnPhase := by
  unfold turnPhase
  fun_prop

theorem norm_turnPhase (t : unitInterval) : ‖turnPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem sub_center (k : Fin 17) (i : Fin 20) :
    (i.val : ℂ) - MarkedPlumbingAtlasDefs.plumbingCenter k = (turnOffset k i : ℂ) / 2 := by
  unfold turnOffset MarkedPlumbingAtlasDefs.plumbingCenter
  push_cast
  ring

theorem norm_sub_center (k : Fin 17) (i : Fin 20) :
    ‖(i.val : ℂ) - MarkedPlumbingAtlasDefs.plumbingCenter k‖ = |(turnOffset k i : ℝ)| / 2 := by
  rw [sub_center, norm_div, Complex.norm_intCast, Complex.norm_two]

theorem exists_log_rot (B : ℂ) (hB : B ≠ 0) :
    ∃ θ : C(unitInterval, ℂ), (∀ t, B * turnPhase t = Complex.exp (θ t)) ∧
      θ 1 - θ 0 = ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
  refine ⟨⟨fun t ↦ Complex.log B + (((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I,
    by fun_prop⟩, fun t ↦ ?_, ?_⟩
  · change B * turnPhase t =
      Complex.exp (Complex.log B + (((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
    rw [Complex.exp_add, Complex.exp_log hB]
    rfl
  · change (Complex.log B + ((((1 : unitInterval) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) -
      (Complex.log B + ((((0 : unitInterval) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = _
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
    push_cast
    ring

theorem exists_log_disc (A r : ℂ) (hA : A ≠ 0) (hr : ‖r‖ < 1) :
    ∃ θ : C(unitInterval, ℂ), (∀ t, A * (1 + r * turnPhase t) = Complex.exp (θ t)) ∧
      θ 1 - θ 0 = ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
  have hslit : ∀ t, 1 + r * turnPhase t ∈ Complex.slitPlane := by
    intro t
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have h1 : |(r * turnPhase t).re| ≤ ‖r * turnPhase t‖ := Complex.abs_re_le_norm _
    rw [norm_mul, norm_turnPhase, mul_one] at h1
    rw [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le (r * turnPhase t).re]
  have hc : Continuous fun t ↦ 1 + r * turnPhase t :=
    continuous_const.add (continuous_const.mul continuous_turnPhase)
  refine ⟨⟨fun t ↦ Complex.log A + Complex.log (1 + r * turnPhase t),
    continuous_const.add (hc.clog hslit)⟩, fun t ↦ ?_, ?_⟩
  · change A * (1 + r * turnPhase t) =
      Complex.exp (Complex.log A + Complex.log (1 + r * turnPhase t))
    rw [Complex.exp_add, Complex.exp_log hA, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t))]
  · change (Complex.log A + Complex.log (1 + r * turnPhase 1)) -
      (Complex.log A + Complex.log (1 + r * turnPhase 0)) = _
    rw [turnPhase_one, turnPhase_zero, sub_self, Int.cast_zero, zero_mul]

theorem pair_lift (k : Fin 17) (x y : Fin 20) (h : pairOK k x y) :
    ∃ θ : C(unitInterval, ℂ), (∀ t, turnPos k t x - turnPos k t y = Complex.exp (θ t)) ∧
      θ 1 - θ 0 = (pairN k x y : ℂ) * (2 * Real.pi * Complex.I) := by
  unfold pairOK at h
  obtain ⟨hxy, h⟩ := h
  have hxy' : (x.val : ℂ) - y.val ≠ 0 :=
    sub_ne_zero.mpr fun e ↦ hxy (Fin.ext (by exact_mod_cast e))
  by_cases hx : k ∈ MarkedPlumbingAtlasDefs.plumbingChain x <;>
    by_cases hy : k ∈ MarkedPlumbingAtlasDefs.plumbingChain y
  · obtain ⟨θ, hθ, h1⟩ := exists_log_rot _ hxy'
    refine ⟨θ, fun t ↦ ?_, ?_⟩
    · rw [← hθ t]
      unfold turnPos
      rw [if_pos hx, if_pos hy]
      ring
    · unfold pairN
      rw [if_pos ⟨hx, hy⟩, h1]
  · have hlt : (turnOffset k x).natAbs < (turnOffset k y).natAbs := by
      rcases h with h | h | h | h
      · exact absurd h.2 hy
      · exact absurd hx h.1
      · exact h.2.2
      · exact absurd hx h.1
    have hlt' : |(turnOffset k x : ℝ)| < |(turnOffset k y : ℝ)| := by
      have h' := (Nat.cast_lt (α := ℝ)).mpr hlt
      rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h'
      exact h'
    have hnx := norm_sub_center k x
    have hny := norm_sub_center k y
    have hpos : 0 < ‖(y.val : ℂ) - MarkedPlumbingAtlasDefs.plumbingCenter k‖ := by
      rw [hny]
      linarith [abs_nonneg (turnOffset k x : ℝ)]
    have hA : MarkedPlumbingAtlasDefs.plumbingCenter k - (y.val : ℂ) ≠ 0 := by
      rw [← norm_pos_iff, norm_sub_rev]
      exact hpos
    have hr : ‖((x.val : ℂ) - MarkedPlumbingAtlasDefs.plumbingCenter k) /
        (MarkedPlumbingAtlasDefs.plumbingCenter k - (y.val : ℂ))‖ < 1 := by
      rw [norm_div, norm_sub_rev (MarkedPlumbingAtlasDefs.plumbingCenter k),
        div_lt_one hpos, hnx, hny]
      linarith
    obtain ⟨θ, hθ, h1⟩ := exists_log_disc _ _ hA hr
    refine ⟨θ, fun t ↦ ?_, ?_⟩
    · rw [← hθ t]
      unfold turnPos
      rw [if_pos hx, if_neg hy, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hA]
      ring
    · unfold pairN
      rw [if_neg fun h ↦ hy h.2, h1]
  · have hlt : (turnOffset k y).natAbs < (turnOffset k x).natAbs := by
      rcases h with h | h | h | h
      · exact absurd h.1 hx
      · exact absurd hy h.2
      · exact absurd h.1 hx
      · exact h.2.2
    have hlt' : |(turnOffset k y : ℝ)| < |(turnOffset k x : ℝ)| := by
      have h' := (Nat.cast_lt (α := ℝ)).mpr hlt
      rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h'
      exact h'
    have hnx := norm_sub_center k x
    have hny := norm_sub_center k y
    have hpos : 0 < ‖(x.val : ℂ) - MarkedPlumbingAtlasDefs.plumbingCenter k‖ := by
      rw [hnx]
      linarith [abs_nonneg (turnOffset k y : ℝ)]
    have hA : (x.val : ℂ) - MarkedPlumbingAtlasDefs.plumbingCenter k ≠ 0 :=
      norm_pos_iff.mp hpos
    have hr : ‖-(((y.val : ℂ) - MarkedPlumbingAtlasDefs.plumbingCenter k) /
        ((x.val : ℂ) - MarkedPlumbingAtlasDefs.plumbingCenter k))‖ < 1 := by
      rw [norm_neg, norm_div, div_lt_one hpos, hnx, hny]
      linarith
    obtain ⟨θ, hθ, h1⟩ := exists_log_disc _ _ hA hr
    refine ⟨θ, fun t ↦ ?_, ?_⟩
    · rw [← hθ t]
      unfold turnPos
      rw [if_neg hx, if_pos hy, mul_add, mul_one, neg_mul, mul_neg, ← mul_assoc,
        mul_div_cancel₀ _ hA]
      ring
    · unfold pairN
      rw [if_neg fun h ↦ hx h.1, h1]
  · refine ⟨ContinuousMap.const unitInterval (Complex.log ((x.val : ℂ) - y.val)),
      fun t ↦ ?_, ?_⟩
    · change turnPos k t x - turnPos k t y = Complex.exp (Complex.log ((x.val : ℂ) - y.val))
      rw [Complex.exp_log hxy']
      unfold turnPos
      rw [if_neg hx, if_neg hy]
    · unfold pairN
      rw [if_neg fun h ↦ hx h.1]
      change Complex.log ((x.val : ℂ) - y.val) - Complex.log ((x.val : ℂ) - y.val) = _
      rw [sub_self, Int.cast_zero, zero_mul]

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadoutProofs

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout


local notation "Braid" => (FundamentalGroup _
  (marked_plumbing_configuration marked_plumbing_basepoint))

set_option maxHeartbeats 400000 in
theorem marked_plumbing_cross_ratio_winding_aux (j k : Fin 17)
    (u : C({p : Fin 20 → OnePoint ℂ // Function.Injective p}, {z : ℂ // z ≠ 0}))
    (hu : ∀ (p : {p : Fin 20 → OnePoint ℂ // Function.Injective p}) (z : Fin 20 → ℂ),
      (∀ i, p.val i = (z i : OnePoint ℂ)) →
      ((u p : {z : ℂ // z ≠ 0}) : ℂ) =
        (z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 19)) -
            z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j + 19))) *
          (z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 18)) -
            z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j))) /
        ((z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 19)) -
            z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j))) *
          (z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 18)) -
            z (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j + 19))))) :
    ∃ θ : C(unitInterval, ℂ),
      (∀ t, ((u (marked_plumbing_configuration (marked_plumbing_positiveLoop k t)) :
          {z : ℂ // z ≠ 0}) : ℂ) = Complex.exp (θ t)) ∧
      θ 1 - θ 0 = ((if j = k then 1 else 0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
  obtain ⟨h1, h2, h3, h4, hn⟩ :=
    MarkedReferenceBraidReadoutProofs.plumbing_pair_table j k
  obtain ⟨θ1, e1, d1⟩ := MarkedReferenceBraidReadoutProofs.pair_lift k _ _ h1
  obtain ⟨θ2, e2, d2⟩ := MarkedReferenceBraidReadoutProofs.pair_lift k _ _ h2
  obtain ⟨θ3, e3, d3⟩ := MarkedReferenceBraidReadoutProofs.pair_lift k _ _ h3
  obtain ⟨θ4, e4, d4⟩ := MarkedReferenceBraidReadoutProofs.pair_lift k _ _ h4
  refine ⟨⟨fun t ↦ θ1 t + θ2 t - θ3 t - θ4 t, by fun_prop⟩, fun t ↦ ?_, ?_⟩
  · change _ = Complex.exp (θ1 t + θ2 t - θ3 t - θ4 t)
    have hz : ∀ i, (marked_plumbing_configuration (marked_plumbing_positiveLoop k t)).val i =
        ((MarkedReferenceBraidReadoutProofs.turnPos k t i : ℂ) : OnePoint ℂ) := by
      intro i
      rw [marked_plumbing_pair_fullTurn k t i]
      unfold MarkedReferenceBraidReadoutProofs.turnPos MarkedReferenceBraidReadoutProofs.turnPhase
      by_cases hi : k ∈ MarkedPlumbingAtlasDefs.plumbingChain i
      · simp only [if_pos hi]
      · simp only [if_neg hi]
    rw [hu (marked_plumbing_configuration (marked_plumbing_positiveLoop k t))
      (MarkedReferenceBraidReadoutProofs.turnPos k t) hz,
      Complex.exp_sub, Complex.exp_sub, Complex.exp_add, ← e1 t, ← e2 t, ← e3 t, ← e4 t,
      div_div]
  · change (θ1 1 + θ2 1 - θ3 1 - θ4 1) - (θ1 0 + θ2 0 - θ3 0 - θ4 0) = _
    rw [← hn]
    push_cast
    linear_combination d1 + d2 - d3 - d4

set_option maxHeartbeats 400000 in
theorem marked_plumbing_twist_winding_aux :
    ∃ w : Braid →* Multiplicative (Fin 17 → ℚ), ∀ j,
      w (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1) := by
  classical
  have hdist : ∀ j : Fin 17,
      (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 19)) ≠
          (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 18)) ∧
        (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 19)) ≠
          (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j + 19)) ∧
        (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 19)) ≠
          (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j)) ∧
        (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 18)) ≠
          (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j + 19)) ∧
        (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 18)) ≠
          (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j)) ∧
        (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j + 19)) ≠
          (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j)) := by
    decide
  choose u hu using fun j : Fin 17 ↦
    HodgeLean.Foundations.NonzeroWinding.cross_ratio_unit (n := 20)
      (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 19))
      (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft j + 18))
      (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j + 19))
      (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight j))
      (hdist j).1 (hdist j).2.1 (hdist j).2.2.1 (hdist j).2.2.2.1 (hdist j).2.2.2.2.1
      (hdist j).2.2.2.2.2
  choose W hW using fun j : Fin 17 ↦
    HodgeLean.Foundations.NonzeroWinding.nonzero_winding_hom (u j)
      (marked_plumbing_configuration marked_plumbing_basepoint)
  refine ⟨{ toFun := fun g ↦ Multiplicative.ofAdd fun j ↦
              ((Multiplicative.toAdd (W j g) : ℤ) : ℚ)
            map_one' := ?_
            map_mul' := ?_ }, fun k ↦ ?_⟩
  · funext j
    change ((Multiplicative.toAdd (W j 1) : ℤ) : ℚ) = 0
    rw [map_one, toAdd_one, Int.cast_zero]
  · intro g h
    funext j
    change ((Multiplicative.toAdd (W j (g * h)) : ℤ) : ℚ) =
      ((Multiplicative.toAdd (W j g) : ℤ) : ℚ) + ((Multiplicative.toAdd (W j h) : ℤ) : ℚ)
    rw [map_mul, toAdd_mul, Int.cast_add]
  · funext j
    obtain ⟨θ, hθ, hθ1⟩ := marked_plumbing_cross_ratio_winding_aux j k (u j) (hu j)
    have hk : markedPhiPositiveBraid k = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((marked_plumbing_positiveLoop k).map
          marked_plumbing_configuration.continuous)) := rfl
    change ((Multiplicative.toAdd (W j (markedPhiPositiveBraid k)) : ℤ) : ℚ) =
      Pi.single (M := fun _ ↦ ℚ) k 1 j
    rw [hk, hW j _ θ _ (fun t ↦ hθ t) hθ1, toAdd_ofAdd, Pi.single_apply]
    split_ifs <;> simp only [Int.cast_one, Int.cast_zero]

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout
