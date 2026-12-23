module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransportDefs
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedSlice
import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section
open scoped UpperHalfPlane
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

private def meridianPhase (t : ℝ) : ℂ :=
  Complex.exp (((t * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)

private theorem meridianPhase_add (s t : ℝ) :
    meridianPhase (s + t) = meridianPhase s * meridianPhase t := by
  unfold meridianPhase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem meridianPhase_int (n : ℤ) : meridianPhase (n : ℝ) = 1 := by
  unfold meridianPhase
  push_cast
  rw [mul_assoc, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private def meridianPhaseMap (j : Fin 17) :
    C(ℝ, {q : marked_plumbing_neighborhood // ∀ k, q.val k ≠ 0}) := by
  let q (t : ℝ) (k : Fin 17) := if k = j then meridianPhase t else 1
  have hnorm (t : ℝ) (k : Fin 17) : ‖q t k‖ = 1 := by
    by_cases hk : k = j
    · simpa only [q, if_pos hk, meridianPhase] using
        Complex.norm_exp_ofReal_mul_I (t * (2 * Real.pi))
    · simp only [q, if_neg hk, norm_one]
  have hmem (t : ℝ) : q t ∈ marked_plumbing_neighborhood := by
    apply Set.mem_iInter.mpr
    intro k
    change ‖q t k‖ < (1001 / 1000 : ℝ)
    rw [hnorm]
    norm_num
  have hne (t : ℝ) (k : Fin 17) : q t k ≠ 0 := by
    intro h
    exact zero_ne_one ((norm_eq_zero.mpr h).symm.trans (hnorm t k))
  have hcont : Continuous q := by
    apply continuous_pi
    intro k
    by_cases hk : k = j
    · simp only [q, if_pos hk, meridianPhase]
      fun_prop
    · simp only [q, if_neg hk]
      exact continuous_const
  exact ⟨fun t ↦ ⟨⟨q t, hmem t⟩, hne t⟩, (hcont.subtype_mk _).subtype_mk _⟩

private theorem meridianPhaseMap_period (j : Fin 17) (t : ℝ) (n : ℤ) :
    meridianPhaseMap j (t + n) = meridianPhaseMap j t := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change (if k = j then meridianPhase (t + n) else 1) =
    (if k = j then meridianPhase t else 1)
  rw [meridianPhase_add, meridianPhase_int, mul_one]

private theorem meridianPhaseMap_int (j : Fin 17) (n : ℤ) :
    meridianPhaseMap j n = marked_plumbing_basepoint := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change (if k = j then meridianPhase (n : ℝ) else 1) = 1
  rw [meridianPhase_int, ite_self]

private def meridianProjectedPath (j : Fin 17) (a b : ℤ)
    (p : Path (a : ℝ) (b : ℝ)) :
    Path marked_plumbing_basepoint marked_plumbing_basepoint :=
  (p.map (meridianPhaseMap j).continuous).cast
    (meridianPhaseMap_int j a).symm (meridianPhaseMap_int j b).symm

private def meridianTurn (j : Fin 17) (n : ℤ) :
    FundamentalGroup _ marked_plumbing_basepoint :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (meridianProjectedPath j 0 n (Path.segment ((0 : ℤ) : ℝ) (n : ℝ))))

private theorem meridianTurn_zero (j : Fin 17) : meridianTurn j 0 = 1 := by
  rw [meridianTurn, FundamentalGroup.one_def]
  apply congrArg FundamentalGroup.fromPath
  rw [← Path.Homotopic.Quotient.mk_refl]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  change meridianPhaseMap j (Path.segment ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) t) = _
  rw [Path.segment_same]
  exact meridianPhaseMap_int j 0

private theorem meridianTurn_add (j : Fin 17) (a b : ℤ) :
    meridianTurn j (a + b) = meridianTurn j b * meridianTurn j a := by
  let p : Path ((0 : ℤ) : ℝ) (a : ℝ) := Path.segment ((0 : ℤ) : ℝ) (a : ℝ)
  let q : Path (a : ℝ) ((a + b : ℤ) : ℝ) := Path.segment (a : ℝ) ((a + b : ℤ) : ℝ)
  have hq : meridianProjectedPath j a (a + b) q =
      meridianProjectedPath j 0 b (Path.segment ((0 : ℤ) : ℝ) (b : ℝ)) := by
    apply Path.ext
    funext t
    change meridianPhaseMap j (q t) = meridianPhaseMap j (Path.segment ((0 : ℤ) : ℝ) (b : ℝ) t)
    rw [show q t = Path.segment ((0 : ℤ) : ℝ) (b : ℝ) t + a by
      simp only [q, Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul,
        Int.cast_add, Int.cast_zero]
      ring, meridianPhaseMap_period]
  -- Project the concatenation using the common basepoint at every integer.
  have htrans : meridianProjectedPath j 0 (a + b) (p.trans q) =
      (meridianProjectedPath j 0 a p).trans (meridianProjectedPath j a (a + b) q) := by
    unfold meridianProjectedPath
    rw [Path.map_trans, Path.cast_trans _ _ _ (meridianPhaseMap_int j a).symm]
  have hhom := (SimplyConnectedSpace.paths_homotopic
    (Path.segment ((0 : ℤ) : ℝ) ((a + b : ℤ) : ℝ)) (p.trans q)).map
      (meridianPhaseMap j)
  have heq : Path.Homotopic.Quotient.mk
      (meridianProjectedPath j 0 (a + b) (Path.segment ((0 : ℤ) : ℝ) ((a + b : ℤ) : ℝ))) =
      Path.Homotopic.Quotient.mk (meridianProjectedPath j 0 (a + b) (p.trans q)) :=
    Quotient.sound
      (hhom.pathCast (meridianPhaseMap_int j 0).symm (meridianPhaseMap_int j (a + b)).symm)
  unfold meridianTurn
  rw [FundamentalGroup.mul_def, ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg FundamentalGroup.fromPath
    (heq.trans (congrArg Path.Homotopic.Quotient.mk (htrans.trans (congrArg
      (fun r ↦ (meridianProjectedPath j 0 a p).trans r) hq))))

private theorem meridianTurn_one (j : Fin 17) :
    meridianTurn j 1 = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (marked_plumbing_positiveLoop j)) := by
  unfold meridianTurn
  apply congrArg FundamentalGroup.fromPath
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change (if k = j then meridianPhase (Path.segment ((0 : ℤ) : ℝ) ((1 : ℤ) : ℝ) t) else 1) =
    (if k = j then meridianPhase (t : ℝ) else 1)
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul, Int.cast_zero, Int.cast_one,
    mul_zero, mul_one, zero_add]

private theorem meridianTurn_signed (j : Fin 17) (n : ℕ) (rev : Bool) :
    meridianTurn j (if rev then -(n : ℤ) else n) =
      (if rev then (meridianTurn j 1)⁻¹ else meridianTurn j 1) ^ n := by
  have hinv : meridianTurn j (-1) = (meridianTurn j 1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← meridianTurn_add, show (1 : ℤ) + (-1) = 0 by decide, meridianTurn_zero]
  induction n with
  | zero =>
    cases rev <;> simp only [Bool.false_eq_true, if_false, if_true, Int.ofNat_zero,
      neg_zero, pow_zero, meridianTurn_zero]
  | succ n ih =>
    rw [show (if rev then -((n + 1 : ℕ) : ℤ) else ((n + 1 : ℕ) : ℤ)) =
      (if rev then -1 else 1) + (if rev then -(n : ℤ) else n) by
        cases rev <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.cast_add,
          Nat.cast_one] <;> ring, meridianTurn_add, ih, pow_succ]
    cases rev <;> simp only [Bool.false_eq_true, if_false, if_true, hinv]

private def meridianHorizontal (z : Fin 17 → ℍ) (j : Fin 17) :
    Path z (boundary_polydiscDeck j z) := by
  let lift (t : unitInterval) (k : Fin 17) :=
    if k = j then (t : ℝ) +ᵥ z k else z k
  have hc : Continuous lift := by
    apply continuous_pi
    intro k
    by_cases hk : k = j
    · simp only [lift, if_pos hk]
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      simp only [Function.comp_def, UpperHalfPlane.coe_vadd]
      fun_prop
    · simp only [lift, if_neg hk]
      exact continuous_const
  refine ⟨⟨lift, hc⟩, ?_, ?_⟩
  · funext k
    by_cases hk : k = j
    · change (if k = j then (0 : ℝ) +ᵥ z k else z k) = z k
      rw [if_pos hk, zero_vadd]
    · simp only [lift, if_neg hk]
  · funext k
    by_cases hk : k = j
    · subst k
      change (if j = j then (1 : ℝ) +ᵥ z j else z j) = boundary_polydiscDeck j z j
      simp only [if_true, boundary_polydiscDeck, Function.update_self]
    · simp only [lift, if_neg hk, boundary_polydiscDeck, Function.update_of_ne hk]

private theorem meridianHorizontal_cover (z : Fin 17 → ℍ) (j k : Fin 17)
    (t : unitInterval) :
    (boundary_cover 17 (meridianHorizontal z j t)).val k =
      (boundary_cover 17 z).val k * (if k = j then meridianPhase (t : ℝ) else 1) := by
  by_cases hk : k = j
  · change (e1_cover (if k = j then (t : ℝ) +ᵥ z k else z k) : ℂ) = _
    rw [if_pos hk, if_pos hk]
    change Complex.exp (2 * Real.pi * Complex.I * ↑((t : ℝ) +ᵥ z k) / (1 : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * ↑(z k) / (1 : ℝ)) * meridianPhase (t : ℝ)
    unfold meridianPhase
    rw [UpperHalfPlane.coe_vadd, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  · change (e1_cover (if k = j then (t : ℝ) +ᵥ z k else z k) : ℂ) = _
    rw [if_neg hk, if_neg hk, mul_one]
    rfl

private theorem meridianPhase_signed_pow (rev : Bool) (n : ℕ) (t : ℝ) :
    (if rev then starRingEnd ℂ (meridianPhase t) else meridianPhase t) ^ n =
      meridianPhase (t * ((if rev then -(n : ℤ) else n : ℤ) : ℝ)) := by
  have hconj : starRingEnd ℂ (meridianPhase t) = meridianPhase (-t) := by
    unfold meridianPhase
    rw [← Complex.exp_conj]
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  have hpow (s : ℝ) : meridianPhase s ^ n = meridianPhase (s * n) := by
    unfold meridianPhase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  cases rev <;> simp only [Bool.false_eq_true, if_false, if_true, hconj, hpow,
    Int.cast_neg, Int.cast_natCast, neg_mul, mul_neg]

theorem marked_plumbing_signed_meridian_on_torus_aux
    (z₀ : Fin 17 → ℍ) (c : Fin 17 → ℕ) (rev : Bool)
    (f : C(boundary_punctured 17, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}))
    (hbase : f (boundary_cover 17 z₀) = marked_plumbing_basepoint)
    (hpower : ∀ (b : boundary_punctured 17),
      (∀ k : Fin 17, ‖b.val k‖ = ‖(boundary_cover 17 z₀).val k‖) →
      ∀ k : Fin 17,
      (f b).val.val k =
        (let u := b.val k / (boundary_cover 17 z₀).val k
         if rev then starRingEnd ℂ u else u) ^ c k) :
    ∀ j, markedPhiBoundaryBraid f hbase (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))) =
      (if rev then (markedPhiPositiveBraid j)⁻¹ else markedPhiPositiveBraid j) ^ c j := by
  intro j
  letI : SimplyConnectedSpace (Fin 17 → ℍ) := boundary_cover_simplyConnected 17
  let p := ((meridianHorizontal z₀ j).map (boundary_cover 17).continuous).cast
    rfl (boundary_cover_deck j z₀).symm
  have hp : Path.Homotopic.Quotient.mk (boundary_loop z₀ j) =
      Path.Homotopic.Quotient.mk p := by
    exact Quotient.sound (((SimplyConnectedSpace.paths_homotopic
      (PathConnectedSpace.somePath z₀ (boundary_polydiscDeck j z₀))
      (meridianHorizontal z₀ j)).map (boundary_cover 17)).pathCast rfl
        (boundary_cover_deck j z₀).symm)
  let n : ℤ := if rev then -(c j : ℤ) else c j
  -- The normalized horizontal lift has unit modulus, so the torus premise applies.
  have hpath : (p.map f.continuous).cast hbase.symm hbase.symm =
      meridianProjectedPath j 0 n (Path.segment ((0 : ℤ) : ℝ) (n : ℝ)) := by
    apply Path.ext
    funext t
    apply Subtype.ext
    apply Subtype.ext
    funext k
    let b := boundary_cover 17 (meridianHorizontal z₀ j t)
    have hb (k : Fin 17) : ‖b.val k‖ = ‖(boundary_cover 17 z₀).val k‖ := by
      change ‖(boundary_cover 17 (meridianHorizontal z₀ j t)).val k‖ = _
      rw [meridianHorizontal_cover, norm_mul]
      by_cases hk : k = j
      · rw [if_pos hk, meridianPhase, Complex.norm_exp_ofReal_mul_I, mul_one]
      · rw [if_neg hk, norm_one, mul_one]
    have hnz : (boundary_cover 17 z₀).val k ≠ 0 :=
      norm_pos_iff.mp (e1_cover (z₀ k)).property.1
    have hratio : b.val k / (boundary_cover 17 z₀).val k =
        (if k = j then meridianPhase (t : ℝ) else 1) := by
      change (boundary_cover 17 (meridianHorizontal z₀ j t)).val k / _ = _
      rw [meridianHorizontal_cover]
      exact mul_div_cancel_left₀ _ hnz
    change (f b).val.val k =
      (if k = j then meridianPhase (Path.segment ((0 : ℤ) : ℝ) (n : ℝ) t) else 1)
    rw [hpower b hb k, hratio]
    by_cases hk : k = j
    · subst k
      simp only [if_true, Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul,
        Int.cast_zero, mul_zero, zero_add]
      exact meridianPhase_signed_pow rev (c j) t
    · simp only [if_neg hk, map_one, ite_self, one_pow]
  rw [hp]
  have hm : FundamentalGroup.mapOfEq f hbase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = meridianTurn j n := by
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, hpath]
    rfl
  unfold markedPhiBoundaryBraid
  rw [MonoidHom.comp_apply, hm, meridianTurn_signed, map_pow]
  cases rev <;>
    simp only [Bool.false_eq_true, if_false, if_true, map_inv, meridianTurn_one,
      markedPhiPositiveBraid]

#print axioms marked_plumbing_signed_meridian_on_torus_aux

end HodgeLean.Foundations.Program.G34Native
