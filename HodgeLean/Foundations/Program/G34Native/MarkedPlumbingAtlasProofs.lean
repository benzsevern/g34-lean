module

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlasDefs

@[expose] public section

namespace HodgeLean.Foundations.Program.G34Native

namespace MarkedPlumbingAtlasProofs

open MarkedPlumbingAtlasDefs

private def scaleBound : ℚ := 1001 / 1000

private def chainCenter (leaf : ℕ) : List (Fin 17) → ℚ
  | [] => leaf
  | j :: _ => ((plumbingLeft j : ℚ) + plumbingRight j) / 2 - 1

private def chainRadius : List (Fin 17) → ℚ
  | [] => 0
  | j :: tail =>
    scaleBound ^ (tail.length + 1) * ((plumbingRight j : ℚ) - plumbingLeft j) / 2

-- Check that the inflated disk for each child stays within its parent's bound
-- after the parent scale. The empty path represents the singleton leaf.
private def fits (leaf : ℕ) : List (Fin 17) → Bool
  | [] => true
  | j :: tail =>
    decide (scaleBound *
      (chainRadius tail + |chainCenter leaf tail - chainCenter leaf (j :: tail)|)
        ≤ chainRadius (j :: tail)) && fits leaf tail

-- Drop common ancestors and check the inflated disks at the first split.
private def separates (a b : ℕ) : List (Fin 17) → List (Fin 17) → Bool
  | j :: xs, k :: ys =>
    if j = k then separates a b xs ys
    else decide (chainRadius (j :: xs) + chainRadius (k :: ys) <
      |chainCenter a (j :: xs) - chainCenter b (k :: ys)|)
  | xs, ys => decide (chainRadius xs + chainRadius ys < |chainCenter a xs - chainCenter b ys|)

private theorem chain_fits (i : Fin 20) : fits i.val (plumbingChain i) = true := by
  fin_cases i <;> decide +kernel

private theorem chains_separate (i k : Fin 20) (hne : i ≠ k) :
    separates i.val k.val (plumbingChain i) (plumbingChain k) = true := by
  revert k hne
  fin_cases i <;> decide +kernel

private theorem center_cons (leaf : ℕ) (j : Fin 17) (tail : List (Fin 17)) :
    ((chainCenter leaf (j :: tail) : ℝ) : ℂ) = plumbingCenter j := by
  simp only [chainCenter, plumbingCenter, Rat.cast_sub, Rat.cast_div, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]

private theorem center_distance (a b : ℚ) :
    ‖((a : ℝ) : ℂ) - ((b : ℝ) : ℂ)‖ = (|a - b| : ℚ) := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Rat.cast_abs, Rat.cast_sub]

private theorem position_bound (q : Fin 17 → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ (scaleBound : ℝ)) (leaf : ℕ) (xs : List (Fin 17))
    (hfit : fits leaf xs = true) :
    ‖plumbingPosition q leaf xs - ((chainCenter leaf xs : ℝ) : ℂ)‖ ≤
      (chainRadius xs : ℝ) := by
  induction xs with
  | nil =>
    simp only [plumbingPosition, chainCenter, chainRadius, Rat.cast_natCast,
      Complex.ofReal_natCast, sub_self, norm_zero, Rat.cast_zero, le_refl]
  | cons j xs ih =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    have hbound := ih hfit.2
    have hdist :
        ‖plumbingPosition q leaf xs - ((chainCenter leaf (j :: xs) : ℝ) : ℂ)‖ ≤
          (chainRadius xs : ℝ) + (|chainCenter leaf xs - chainCenter leaf (j :: xs)| : ℚ) := by
      calc
        _ ≤ ‖plumbingPosition q leaf xs - ((chainCenter leaf xs : ℝ) : ℂ)‖ +
            ‖((chainCenter leaf xs : ℝ) : ℂ) - ((chainCenter leaf (j :: xs) : ℝ) : ℂ)‖ := by
          simpa only [dist_eq_norm] using
            (dist_triangle (plumbingPosition q leaf xs) (((chainCenter leaf xs : ℝ) : ℂ))
              (((chainCenter leaf (j :: xs) : ℝ) : ℂ)))
        _ ≤ _ := add_le_add hbound (center_distance _ _).le
    calc
      _ = ‖q j‖ *
          ‖plumbingPosition q leaf xs - ((chainCenter leaf (j :: xs) : ℝ) : ℂ)‖ := by
        rw [center_cons, plumbingPosition, add_sub_cancel_left, norm_mul]
      _ ≤ (scaleBound : ℝ) *
          ((chainRadius xs : ℝ) + (|chainCenter leaf xs - chainCenter leaf (j :: xs)| : ℚ)) :=
        mul_le_mul (hq j) hdist (norm_nonneg _) (by norm_num [scaleBound])
      _ ≤ _ := by exact_mod_cast hfit.1

private theorem positions_ne_of_gap (q : Fin 17 → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ (scaleBound : ℝ)) (a b : ℕ) (xs ys : List (Fin 17))
    (hx : fits a xs = true) (hy : fits b ys = true)
    (hgap : chainRadius xs + chainRadius ys < |chainCenter a xs - chainCenter b ys|) :
    plumbingPosition q a xs ≠ plumbingPosition q b ys := by
  intro heq
  have ha := position_bound q hq a xs hx
  have hb := position_bound q hq b ys hy
  have hgapReal : (chainRadius xs : ℝ) + (chainRadius ys : ℝ) <
      (|chainCenter a xs - chainCenter b ys| : ℚ) := by exact_mod_cast hgap
  apply (not_le_of_gt hgapReal)
  rw [← center_distance]
  calc
    _ ≤ ‖plumbingPosition q a xs - ((chainCenter a xs : ℝ) : ℂ)‖ +
        ‖plumbingPosition q b ys - ((chainCenter b ys : ℝ) : ℂ)‖ := by
      rw [← heq, norm_sub_rev (plumbingPosition q a xs) (((chainCenter a xs : ℚ) : ℝ) : ℂ)]
      simpa only [dist_eq_norm] using dist_triangle
        (((chainCenter a xs : ℚ) : ℝ) : ℂ) (plumbingPosition q a xs)
        (((chainCenter b ys : ℚ) : ℝ) : ℂ)
    _ ≤ _ := add_le_add ha hb

private theorem positions_ne_of_common_scales (q : Fin 17 → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ (scaleBound : ℝ))
    (a b : ℕ) (xs ys : List (Fin 17))
    (hnz : ∀ j ∈ xs, j ∈ ys → q j ≠ 0)
    (hx : fits a xs = true) (hy : fits b ys = true) (hs : separates a b xs ys = true) :
    plumbingPosition q a xs ≠ plumbingPosition q b ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> exact positions_ne_of_gap q hq a b _ _ hx hy (of_decide_eq_true hs)
  | cons j xs ih =>
    cases ys with
    | nil => exact positions_ne_of_gap q hq a b _ _ hx hy (of_decide_eq_true hs)
    | cons k ys =>
      by_cases hjk : j = k
      · subst k
        simp only [separates, if_pos rfl] at hs
        simp only [fits, Bool.and_eq_true] at hx hy
        intro heq
        simp only [plumbingPosition] at heq
        have hdiff := mul_left_cancel₀ (hnz j List.mem_cons_self List.mem_cons_self) (add_left_cancel heq)
        apply ih ys (fun l hlx hly ↦ hnz l (List.mem_cons_of_mem _ hlx)
          (List.mem_cons_of_mem _ hly)) hx.2 hy.2 hs
        simpa only [sub_add_cancel] using congrArg (fun z : ℂ => z + plumbingCenter j) hdiff
      · simp only [separates, if_neg hjk, decide_eq_true_eq] at hs
        exact positions_ne_of_gap q hq a b _ _ hx hy hs

private theorem positions_ne (q : Fin 17 → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ (scaleBound : ℝ)) (hnz : ∀ j, q j ≠ 0)
    (a b : ℕ) (xs ys : List (Fin 17))
    (hx : fits a xs = true) (hy : fits b ys = true) (hs : separates a b xs ys = true) :
    plumbingPosition q a xs ≠ plumbingPosition q b ys :=
  positions_ne_of_common_scales q hq a b xs ys (fun j _ _ ↦ hnz j) hx hy hs

/-- Two marks separate if their common chain scales are nonzero.
Source: G34 v1.5, Lemma 8.2 and Appendix A, inflated disks at the first split. -/
theorem plumbing_positions_ne_of_common_scales (q : Fin 17 → ℂ)
    (hq : ∀ l, ‖q l‖ ≤ (1001 / 1000 : ℝ)) (i j : Fin 20) (hij : i ≠ j)
    (hnz : ∀ l ∈ plumbingChain i, l ∈ plumbingChain j → q l ≠ 0) :
    plumbingPosition q i.val (plumbingChain i) ≠ plumbingPosition q j.val (plumbingChain j) := by
  have hnorm (l : Fin 17) : ‖q l‖ ≤ (scaleBound : ℝ) := by
    simpa only [scaleBound, Rat.cast_div, Rat.cast_ofNat] using hq l
  exact positions_ne_of_common_scales q hnorm i.val j.val _ _ hnz
    (chain_fits i) (chain_fits j) (chains_separate i j hij)

#print axioms plumbing_positions_ne_of_common_scales

end MarkedPlumbingAtlasProofs

theorem marked_plumbing_distinct_aux (q : marked_plumbing_neighborhood)
    (hq : ∀ j, q.val j ≠ 0) : Function.Injective (marked_plumbing_branches q.val) := by
  intro i k heq
  by_contra hne
  have hnorm (j : Fin 17) : ‖q.val j‖ ≤ (MarkedPlumbingAtlasProofs.scaleBound : ℝ) := by
    have hj := Set.mem_iInter.mp q.property j
    change ‖q.val j‖ < (1001 / 1000 : ℝ) at hj
    simpa only [MarkedPlumbingAtlasProofs.scaleBound, Rat.cast_div, Rat.cast_ofNat] using hj.le
  exact MarkedPlumbingAtlasProofs.positions_ne q.val hnorm hq i.val k.val _ _
    (MarkedPlumbingAtlasProofs.chain_fits i) (MarkedPlumbingAtlasProofs.chain_fits k)
    (MarkedPlumbingAtlasProofs.chains_separate i k hne) (OnePoint.coe_injective heq)

#print axioms marked_plumbing_distinct_aux

end HodgeLean.Foundations.Program.G34Native
