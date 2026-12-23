module

public import HodgeLean.Adapters.CycleClassDivisorLocalDefs
public import HodgeLean.Adapters.CycleClassDivisorLocalProofsPart1

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs
namespace HodgeLean.Adapters

open CategoryTheory.Limits AlgebraicTopology.Simplicial HodgeLean.Foundations.Singular

attribute [local implicit_reducible] ShortComplex.moduleCatMk

/-- If a shuffle starts with a left step, deleting its first vertex omits
vertex zero in the left factor. -/
private theorem ccm17_shuffle_first_left_omit {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (hs : s.1.1.val = 0) (i : Fin (2 + n)) :
    CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s i.succ ≠ 0 := by
  intro he
  have hv := congrArg Fin.val he
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, Fin.val_succ, Fin.val_zero, hs] at hv
  split_ifs at hv <;> omega

/-- If a shuffle starts with a right step, deleting its first vertex omits
vertex zero in the right factor. -/
private theorem ccm17_shuffle_first_right_omit {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (hs : s.1.1.val ≠ 0) (i : Fin (2 + n)) :
    CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s i.succ ≠ 0 := by
  have hab : s.1.1.val < s.1.2.val := s.2
  intro he
  have hv := congrArg Fin.val he
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight, CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, Fin.val_succ, Fin.val_zero] at hv
  split_ifs at hv <;> omega

/-- If a shuffle ends with a left step, deleting its last vertex omits
the last vertex of the left factor. -/
private theorem ccm17_shuffle_last_left_omit {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (hs : s.1.2.val = n + 1) (i : Fin (2 + n)) :
    CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s i.castSucc ≠ Fin.last 2 := by
  intro he
  have hv := congrArg Fin.val he
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, Fin.val_castSucc, Fin.val_last, hs] at hv
  split_ifs at hv <;> omega

/-- If a shuffle ends with a right step, deleting its last vertex omits
the last vertex of the right factor. -/
private theorem ccm17_shuffle_last_right_omit {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (hs : s.1.2.val ≠ n + 1) (i : Fin (2 + n)) :
    CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s i.castSucc ≠ Fin.last n := by
  have hab : s.1.1.val < s.1.2.val := s.2
  have hb := s.1.2.isLt
  intro he
  have hv := congrArg Fin.val he
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight, CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, Fin.val_castSucc, Fin.val_last] at hv
  split_ifs at hv <;> omega

#print axioms ccm17_shuffle_first_left_omit
#print axioms ccm17_shuffle_first_right_omit
#print axioms ccm17_shuffle_last_left_omit
#print axioms ccm17_shuffle_last_right_omit

/-- Between consecutive left steps, deleting the middle vertex omits the
middle left-factor vertex. -/
private theorem ccm17_shuffle_consecutive_left_omit {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (hs : s.1.2.val = s.1.1.val + 1) (i : Fin (2 + n + 1))
    (hi : i.val = s.1.2.val) (j : Fin (2 + n)) :
    CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s (i.succAbove j) ≠ 1 := by
  have hne : (i.succAbove j).val ≠ i.val := by
    intro h
    exact Fin.succAbove_ne i j (Fin.ext h)
  intro he
  have hv := congrArg Fin.val he
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, Fin.val_one] at hv
  split_ifs at hv <;> omega

/-- At a vertex flanked by right steps, deleting the vertex omits its
right-factor vertex. -/
private theorem ccm17_shuffle_consecutive_right_omit {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (i : Fin (2 + n + 1))
    (ha : i.val ≠ s.1.1.val) (ha' : i.val ≠ s.1.1.val + 1)
    (hb : i.val ≠ s.1.2.val) (hb' : i.val ≠ s.1.2.val + 1)
    (j : Fin (2 + n)) :
    CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s (i.succAbove j) ≠ CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s i := by
  have hne : (i.succAbove j).val ≠ i.val := by
    intro h
    exact Fin.succAbove_ne i j (Fin.ext h)
  have hab : s.1.1.val < s.1.2.val := s.2
  intro he
  have hv := congrArg Fin.val he
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight, CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft] at hv
  split_ifs at hv <;> omega

#print axioms ccm17_shuffle_consecutive_left_omit
#print axioms ccm17_shuffle_consecutive_right_omit

/-- Moving the first left step across a neighboring right step does not change
the product face obtained by deleting their common vertex. -/
private theorem ccm17_shuffle_move_first_face {n : ℕ} (s t : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (ha : t.1.1.val = s.1.1.val + 1) (hb : t.1.2 = s.1.2)
    (i : Fin (2 + n + 1)) (hi : i.val = s.1.1.val + 1) :
    (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s (i.succAbove j)) =
      (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft t (i.succAbove j)) ∧
    (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s (i.succAbove j)) =
      (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight t (i.succAbove j)) := by
  have hl : (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s (i.succAbove j)) =
      (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft t (i.succAbove j)) := by
    funext j
    have hne : (i.succAbove j).val ≠ i.val := by
      intro h
      exact Fin.succAbove_ne i j (Fin.ext h)
    apply Fin.ext
    simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, ha, hb]
    split_ifs <;> omega
  refine ⟨hl, ?_⟩
  funext j
  apply Fin.ext
  change (i.succAbove j).val - (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s (i.succAbove j)).val =
    (i.succAbove j).val - (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft t (i.succAbove j)).val
  rw [congrFun hl j]

/-- The analogous face identity when the second left step moves across a
neighboring right step. -/
private theorem ccm17_shuffle_move_second_face {n : ℕ} (s t : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (ha : t.1.1 = s.1.1) (hb : t.1.2.val = s.1.2.val + 1)
    (i : Fin (2 + n + 1)) (hi : i.val = s.1.2.val + 1) :
    (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s (i.succAbove j)) =
      (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft t (i.succAbove j)) ∧
    (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s (i.succAbove j)) =
      (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight t (i.succAbove j)) := by
  have hl : (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s (i.succAbove j)) =
      (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft t (i.succAbove j)) := by
    funext j
    have hne : (i.succAbove j).val ≠ i.val := by
      intro h
      exact Fin.succAbove_ne i j (Fin.ext h)
    apply Fin.ext
    simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, ha, hb]
    split_ifs <;> omega
  refine ⟨hl, ?_⟩
  funext j
  apply Fin.ext
  change (i.succAbove j).val - (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s (i.succAbove j)).val =
    (i.succAbove j).val - (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft t (i.succAbove j)).val
  rw [congrFun hl j]

#print axioms ccm17_shuffle_move_first_face
#print axioms ccm17_shuffle_move_second_face

/-- Sliding either left step one place right reverses the shuffle sign. -/
private theorem ccm17_shuffle_sign_slide {n : ℕ} (s t : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (h : t.1.1.val + t.1.2.val = s.1.1.val + s.1.2.val + 1) :
    (-1 : ℚ) ^ (t.1.1.val + t.1.2.val - 1) =
      -((-1 : ℚ) ^ (s.1.1.val + s.1.2.val - 1)) := by
  have hs : s.1.1.val < s.1.2.val := s.2
  have he : t.1.1.val + t.1.2.val - 1 = (s.1.1.val + s.1.2.val - 1) + 1 := by
    omega
  rw [he, pow_succ, mul_neg_one]

#print axioms ccm17_shuffle_sign_slide

/-- Interchange two adjacent step positions and sort the two left positions. -/
private def ccm17_swapShuffle {n : ℕ} (k : Fin (n + 1))
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n := by
  let e := Equiv.swap k.castSucc k.succ
  let a := e s.1.1
  let b := e s.1.2
  have hab : a ≠ b := fun h => (ne_of_lt s.2) (e.injective h)
  exact if h : a < b then ⟨(a, b), h⟩ else
    ⟨(b, a), lt_of_le_of_ne (le_of_not_gt h) hab.symm⟩

private theorem ccm17_swapShuffle_involutive {n : ℕ} (k : Fin (n + 1)) :
    Function.Involutive (ccm17_swapShuffle k) := by
  intro s
  unfold ccm17_swapShuffle
  dsimp only
  split_ifs with h h' h'
  all_goals apply Subtype.ext; apply Prod.ext
  all_goals simp only [Prod.fst, Prod.snd, Equiv.swap_apply_self]
  all_goals simp_all [not_lt_of_gt s.2, s.2]

#print axioms ccm17_swapShuffle_involutive

/-- A face of a complex shuffle simplex, projected to the small quotient.
The vertex cast only reassociates the natural-number dimension. -/
private def ccm17_smallShuffleFace (q : ℕ) (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2))
    (i : Fin (2 + q * 2 + 1)) :
    (ccm14_smallRelativeComplex (TopCat.of (Fin (q + 1) → ℂ))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))).X (q * 2 + 1) :=
  ((ccm14_smallProjection (TopCat.of (Fin (q + 1) → ℂ))
    (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
    (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))).f (q * 2 + 1)).hom
    (chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex q
      (fun j : Fin (q * 2 + 1 + 1) => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s (i.succAbove ⟨j.val, by omega⟩))
      (fun j : Fin (q * 2 + 1 + 1) => CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s (i.succAbove ⟨j.val, by omega⟩))))

private theorem ccm17_smallShuffleFace_left_zero (q : ℕ)
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2)) (i : Fin (2 + q * 2 + 1)) (a : Fin 3)
    (h : ∀ j, CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s (i.succAbove j) ≠ a) :
    ccm17_smallShuffleFace q s i = 0 :=
  CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex_left_zero q _ _ a (fun j => h _)

private theorem ccm17_smallShuffleFace_right_zero (q : ℕ)
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2)) (i : Fin (2 + q * 2 + 1)) (a : Fin (q * 2 + 1))
    (h : ∀ j, CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s (i.succAbove j) ≠ a) :
    ccm17_smallShuffleFace q s i = 0 :=
  CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex_right_zero q _ _ a (fun j => h _)

private theorem ccm17_smallShuffleFace_eq (q : ℕ)
    (s t : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2)) (i : Fin (2 + q * 2 + 1))
    (hl : (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s (i.succAbove j)) =
      (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft t (i.succAbove j)))
    (hr : (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s (i.succAbove j)) =
      (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight t (i.succAbove j))) :
    ccm17_smallShuffleFace q s i = ccm17_smallShuffleFace q t i := by
  unfold ccm17_smallShuffleFace
  have hl' : (fun j : Fin (q * 2 + 1 + 1) =>
      CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s (i.succAbove ⟨j.val, by omega⟩)) =
      (fun j : Fin (q * 2 + 1 + 1) =>
      CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft t (i.succAbove ⟨j.val, by omega⟩)) := by
    funext j
    exact congrFun hl _
  have hr' : (fun j : Fin (q * 2 + 1 + 1) =>
      CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s (i.succAbove ⟨j.val, by omega⟩)) =
      (fun j : Fin (q * 2 + 1 + 1) =>
      CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight t (i.succAbove ⟨j.val, by omega⟩)) := by
    funext j
    exact congrFun hr _
  rw [hl', hr']

/-- Paired mixed faces cancel as chains in the actual small quotient when
the first left step moves across the adjoining right step. -/
private theorem ccm17_smallShuffleFace_cancel_first (q : ℕ)
    (s t : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2))
    (ha : t.1.1.val = s.1.1.val + 1) (hb : t.1.2 = s.1.2)
    (i : Fin (2 + q * 2 + 1)) (hi : i.val = s.1.1.val + 1) :
    (-1 : ℚ) ^ (s.1.1.val + s.1.2.val - 1) • ccm17_smallShuffleFace q s i +
      (-1 : ℚ) ^ (t.1.1.val + t.1.2.val - 1) • ccm17_smallShuffleFace q t i = 0 := by
  obtain ⟨hl, hr⟩ := ccm17_shuffle_move_first_face s t ha hb i hi
  rw [ccm17_smallShuffleFace_eq q s t i hl hr,
    ccm17_shuffle_sign_slide s t (by rw [ha, hb]; omega)]
  simp only [neg_smul, add_neg_cancel]

/-- Paired mixed faces also cancel when it is the second left step that moves. -/
private theorem ccm17_smallShuffleFace_cancel_second (q : ℕ)
    (s t : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2))
    (ha : t.1.1 = s.1.1) (hb : t.1.2.val = s.1.2.val + 1)
    (i : Fin (2 + q * 2 + 1)) (hi : i.val = s.1.2.val + 1) :
    (-1 : ℚ) ^ (s.1.1.val + s.1.2.val - 1) • ccm17_smallShuffleFace q s i +
      (-1 : ℚ) ^ (t.1.1.val + t.1.2.val - 1) • ccm17_smallShuffleFace q t i = 0 := by
  obtain ⟨hl, hr⟩ := ccm17_shuffle_move_second_face s t ha hb i hi
  rw [ccm17_smallShuffleFace_eq q s t i hl hr,
    ccm17_shuffle_sign_slide s t (by rw [ha, hb]; omega)]
  simp only [neg_smul, add_neg_cancel]

#print axioms ccm17_smallShuffleFace_left_zero
#print axioms ccm17_smallShuffleFace_right_zero
#print axioms ccm17_smallShuffleFace_eq
#print axioms ccm17_smallShuffleFace_cancel_first
#print axioms ccm17_smallShuffleFace_cancel_second

private theorem ccm17_smallShuffleFace_first_zero (q : ℕ)
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2)) : ccm17_smallShuffleFace q s 0 = 0 := by
  by_cases hs : s.1.1.val = 0
  · apply ccm17_smallShuffleFace_left_zero q s 0 0
    intro j
    simpa only [Fin.zero_succAbove] using ccm17_shuffle_first_left_omit s hs j
  · apply ccm17_smallShuffleFace_right_zero q s 0 0
    intro j
    simpa only [Fin.zero_succAbove] using ccm17_shuffle_first_right_omit s hs j

private theorem ccm17_smallShuffleFace_last_zero (q : ℕ)
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2)) :
    ccm17_smallShuffleFace q s (Fin.last (2 + q * 2)) = 0 := by
  by_cases hs : s.1.2.val = q * 2 + 1
  · apply ccm17_smallShuffleFace_left_zero q s _ (Fin.last 2)
    intro j
    simpa only [Fin.succAbove_last] using ccm17_shuffle_last_left_omit s hs j
  · apply ccm17_smallShuffleFace_right_zero q s _ (Fin.last (q * 2))
    intro j
    simpa only [Fin.succAbove_last] using ccm17_shuffle_last_right_omit s hs j

private theorem ccm17_smallShuffleFace_consecutive_left_zero (q : ℕ)
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2)) (hs : s.1.2.val = s.1.1.val + 1)
    (i : Fin (2 + q * 2 + 1)) (hi : i.val = s.1.2.val) :
    ccm17_smallShuffleFace q s i = 0 :=
  ccm17_smallShuffleFace_left_zero q s i 1
    (ccm17_shuffle_consecutive_left_omit s hs i hi)

private theorem ccm17_smallShuffleFace_consecutive_right_zero (q : ℕ)
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2)) (i : Fin (2 + q * 2 + 1))
    (ha : i.val ≠ s.1.1.val) (ha' : i.val ≠ s.1.1.val + 1)
    (hb : i.val ≠ s.1.2.val) (hb' : i.val ≠ s.1.2.val + 1) :
    ccm17_smallShuffleFace q s i = 0 :=
  ccm17_smallShuffleFace_right_zero q s i (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s i)
    (ccm17_shuffle_consecutive_right_omit s i ha ha' hb hb')

#print axioms ccm17_smallShuffleFace_first_zero
#print axioms ccm17_smallShuffleFace_last_zero
#print axioms ccm17_smallShuffleFace_consecutive_left_zero
#print axioms ccm17_smallShuffleFace_consecutive_right_zero

private theorem ccm17_swapShuffle_first_forward {n : ℕ} (k : Fin (n + 1))
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) (ha : s.1.1 = k.castSucc) (hb : s.1.2 ≠ k.succ) :
    (ccm17_swapShuffle k s).1.1.val = s.1.1.val + 1 ∧
      (ccm17_swapShuffle k s).1.2 = s.1.2 := by
  have hab : k.castSucc < s.1.2 := ha ▸ s.2
  have hbk : s.1.2 ≠ k.castSucc := ne_of_gt hab
  have hlt : k.succ < s.1.2 := by
    have hb' : s.1.2.val ≠ k.val + 1 := fun h => hb (Fin.ext h)
    change k.val < s.1.2.val at hab
    change k.val + 1 < s.1.2.val
    omega
  simp only [ccm17_swapShuffle, ha, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hbk hb, dif_pos hlt, Fin.val_succ, Fin.val_castSucc]
  constructor <;> trivial

private theorem ccm17_swapShuffle_second_forward {n : ℕ} (k : Fin (n + 1))
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) (hb : s.1.2 = k.castSucc) :
    (ccm17_swapShuffle k s).1.1 = s.1.1 ∧
      (ccm17_swapShuffle k s).1.2.val = s.1.2.val + 1 := by
  have hab : s.1.1 < k.castSucc := hb ▸ s.2
  have hak : s.1.1 ≠ k.castSucc := ne_of_lt hab
  have hlt : s.1.1 < k.succ := by
    change s.1.1.val < k.val at hab
    change s.1.1.val < k.val + 1
    omega
  have hak' : s.1.1 ≠ k.succ := ne_of_lt hlt
  simp only [ccm17_swapShuffle, hb, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hak hak', dif_pos hlt, Fin.val_succ, Fin.val_castSucc]
  constructor <;> trivial

private theorem ccm17_swapShuffle_first_backward {n : ℕ} (k : Fin (n + 1))
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) (ha : s.1.1 = k.succ) :
    s.1.1.val = (ccm17_swapShuffle k s).1.1.val + 1 ∧
      s.1.2 = (ccm17_swapShuffle k s).1.2 := by
  have hab : k.succ < s.1.2 := ha ▸ s.2
  have hbk' : s.1.2 ≠ k.succ := ne_of_gt hab
  have hlt : k.castSucc < s.1.2 := by
    change k.val + 1 < s.1.2.val at hab
    change k.val < s.1.2.val
    omega
  have hbk : s.1.2 ≠ k.castSucc := ne_of_gt hlt
  simp only [ccm17_swapShuffle, ha, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hbk hbk', dif_pos hlt, Fin.val_succ, Fin.val_castSucc]
  constructor <;> trivial

private theorem ccm17_swapShuffle_second_backward {n : ℕ} (k : Fin (n + 1))
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) (hb : s.1.2 = k.succ) (ha : s.1.1 ≠ k.castSucc) :
    s.1.1 = (ccm17_swapShuffle k s).1.1 ∧
      s.1.2.val = (ccm17_swapShuffle k s).1.2.val + 1 := by
  have hab : s.1.1 < k.succ := hb ▸ s.2
  have hak' : s.1.1 ≠ k.succ := ne_of_lt hab
  have hlt : s.1.1 < k.castSucc := by
    have ha' : s.1.1.val ≠ k.val := fun h => ha (Fin.ext h)
    change s.1.1.val < k.val + 1 at hab
    change s.1.1.val < k.val
    omega
  simp only [ccm17_swapShuffle, hb, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne ha hak', dif_pos hlt, Fin.val_succ, Fin.val_castSucc]
  constructor <;> trivial

private theorem ccm17_swapShuffle_fixed_disjoint {n : ℕ} (k : Fin (n + 1))
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) (ha : s.1.1 ≠ k.castSucc) (ha' : s.1.1 ≠ k.succ)
    (hb : s.1.2 ≠ k.castSucc) (hb' : s.1.2 ≠ k.succ) :
    ccm17_swapShuffle k s = s := by
  apply Subtype.ext
  simp only [ccm17_swapShuffle, Equiv.swap_apply_of_ne_of_ne ha ha',
    Equiv.swap_apply_of_ne_of_ne hb hb', dif_pos s.2]

private theorem ccm17_swapShuffle_fixed_both {n : ℕ} (k : Fin (n + 1))
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) (ha : s.1.1 = k.castSucc) (hb : s.1.2 = k.succ) :
    ccm17_swapShuffle k s = s := by
  have hnot : ¬k.succ < k.castSucc := by
    change ¬k.val + 1 < k.val
    omega
  apply Subtype.ext
  change (ccm17_swapShuffle k s).1 = (s.1.1, s.1.2)
  simp only [ccm17_swapShuffle, ha, hb, Equiv.swap_apply_left,
    Equiv.swap_apply_right, dif_neg hnot]

#print axioms ccm17_swapShuffle_first_forward
#print axioms ccm17_swapShuffle_second_forward
#print axioms ccm17_swapShuffle_first_backward
#print axioms ccm17_swapShuffle_second_backward
#print axioms ccm17_swapShuffle_fixed_disjoint
#print axioms ccm17_swapShuffle_fixed_both

private def ccm17_signedSmallShuffleFace (q : ℕ) (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2))
    (i : Fin (2 + q * 2 + 1)) :=
  (-1 : ℚ) ^ (s.1.1.val + s.1.2.val - 1) • ccm17_smallShuffleFace q s i

/-- Adjacent step interchange pairs every interior face with its negative;
fixed shuffles have a face in one of the two complements. -/
private theorem ccm17_smallShuffleFace_swap_cancel (q : ℕ) (k : Fin (q * 2 + 1))
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2)) (i : Fin (2 + q * 2 + 1))
    (hi : i.val = k.val + 1) :
    ccm17_signedSmallShuffleFace q s i +
      ccm17_signedSmallShuffleFace q (ccm17_swapShuffle k s) i = 0 := by
  unfold ccm17_signedSmallShuffleFace
  by_cases ha : s.1.1 = k.castSucc
  · by_cases hb : s.1.2 = k.succ
    · rw [ccm17_swapShuffle_fixed_both k s ha hb]
      have hz := ccm17_smallShuffleFace_consecutive_left_zero q s
        (by simp only [ha, hb, Fin.val_succ, Fin.val_castSucc]) i
        (by simpa only [hb, Fin.val_succ] using hi)
      rw [hz, smul_zero, add_zero]
    · obtain ⟨hta, htb⟩ := ccm17_swapShuffle_first_forward k s ha hb
      exact ccm17_smallShuffleFace_cancel_first q s _ hta htb i
        (by simpa only [ha, Fin.val_castSucc] using hi)
  by_cases hb : s.1.2 = k.castSucc
  · obtain ⟨hta, htb⟩ := ccm17_swapShuffle_second_forward k s hb
    exact ccm17_smallShuffleFace_cancel_second q s _ hta htb i
      (by simpa only [hb, Fin.val_castSucc] using hi)
  by_cases ha' : s.1.1 = k.succ
  · obtain ⟨hta, htb⟩ := ccm17_swapShuffle_first_backward k s ha'
    have his : i.val = s.1.1.val := by simpa only [ha', Fin.val_succ] using hi
    exact (add_comm _ _).trans
      (ccm17_smallShuffleFace_cancel_first q _ s hta htb i (his.trans hta))
  by_cases hb' : s.1.2 = k.succ
  · obtain ⟨hta, htb⟩ := ccm17_swapShuffle_second_backward k s hb' ha
    have his : i.val = s.1.2.val := by simpa only [hb', Fin.val_succ] using hi
    exact (add_comm _ _).trans
      (ccm17_smallShuffleFace_cancel_second q _ s hta htb i (his.trans htb))
  rw [ccm17_swapShuffle_fixed_disjoint k s ha ha' hb hb']
  have hav : s.1.1.val ≠ k.val := fun h => ha (Fin.ext h)
  have hav' : s.1.1.val ≠ k.val + 1 := fun h => ha' (Fin.ext h)
  have hbv : s.1.2.val ≠ k.val := fun h => hb (Fin.ext h)
  have hbv' : s.1.2.val ≠ k.val + 1 := fun h => hb' (Fin.ext h)
  rw [ccm17_smallShuffleFace_consecutive_right_zero q s i
    (by omega) (by omega) (by omega) (by omega), smul_zero, add_zero]

/-- The signed sum of the projected shuffle faces at every interior vertex
vanishes by the adjacent-step involution. -/
private theorem ccm17_smallShuffleFace_sum_interior (q : ℕ)
    (k : Fin (q * 2 + 1)) (i : Fin (2 + q * 2 + 1)) (hi : i.val = k.val + 1) :
    ∑ s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2), ccm17_signedSmallShuffleFace q s i = 0 := by
  classical
  apply Finset.sum_ninvolution (ccm17_swapShuffle k)
  · intro s
    exact ccm17_smallShuffleFace_swap_cancel q k s i hi
  · intro s hs he
    have h := ccm17_smallShuffleFace_swap_cancel q k s i hi
    rw [he] at h
    have hz : (2 : ℚ) • ccm17_signedSmallShuffleFace q s i = 0 := by
      simpa only [two_smul] using h
    exact hs ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  · intro s
    exact Finset.mem_univ _
  · exact ccm17_swapShuffle_involutive k

#print axioms ccm17_smallShuffleFace_swap_cancel
#print axioms ccm17_smallShuffleFace_sum_interior

/-- The signed shuffle-face sum is zero at every vertex, including both endpoints. -/
private theorem ccm17_smallShuffleFace_sum (q : ℕ) (i : Fin (2 + q * 2 + 1)) :
    ∑ s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2), ccm17_signedSmallShuffleFace q s i = 0 := by
  classical
  by_cases hi0 : i = 0
  · subst i
    apply Finset.sum_eq_zero
    intro s _
    simp only [ccm17_signedSmallShuffleFace, ccm17_smallShuffleFace_first_zero, smul_zero]
  by_cases hil : i = Fin.last (2 + q * 2)
  · subst i
    apply Finset.sum_eq_zero
    intro s _
    simp only [ccm17_signedSmallShuffleFace, ccm17_smallShuffleFace_last_zero, smul_zero]
  have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
  have hvl : i.val ≠ 2 + q * 2 := fun h => hil (Fin.ext h)
  let k : Fin (q * 2 + 1) := ⟨i.val - 1, by omega⟩
  exact ccm17_smallShuffleFace_sum_interior q k i (by dsimp [k]; omega)

/-- The full alternating boundary-face sum vanishes in the small relative
complex, with the shuffle sign and the simplicial boundary sign both retained. -/
private theorem ccm17_smallShuffleFace_boundary_sum (q : ℕ) :
    ∑ s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2), ∑ i : Fin (2 + q * 2 + 1),
      (-1 : ℚ) ^ i.val • ccm17_signedSmallShuffleFace q s i = 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.smul_sum, ccm17_smallShuffleFace_sum, smul_zero]

#print axioms ccm17_smallShuffleFace_sum
#print axioms ccm17_smallShuffleFace_boundary_sum

open scoped Simplicial in
/-- The differential of an affine product simplex, with the source degree
written independently of the predecessor degree. -/
private theorem ccm17_complexProductSimplex_boundary (q n m : ℕ) (h : n = m + 1)
    (a : Fin (n + 1) → Fin 3) (b : Fin (n + 1) → Fin (q * 2 + 1)) :
    (((TopCat.toSSet.obj (TopCat.of (Fin (q + 1) → ℂ))).chainComplex
      (ModuleCat.of ℚ ℚ)).d n m).hom
      (chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex q a b)) =
    ∑ i : Fin (n + 1), (-1 : ℚ) ^ i.val • chainOfSimplex ℚ
      (CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex q
        (fun j : Fin (m + 1) => a (i.succAbove ⟨j.val, by omega⟩))
        (fun j : Fin (m + 1) => b (i.succAbove ⟨j.val, by omega⟩))) := by
  subst n
  change boundary ℚ m _ = _
  rw [boundary_chainOfSimplex]
  apply Finset.sum_congr rfl
  intro i _
  rw [CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex_face]
  rfl

#print axioms ccm17_complexProductSimplex_boundary

/-- The transported shuffle chain is the signed sum of the complex affine
product simplices. -/
theorem CycleClassDivisorLocalProofsPart2.ccm17_complexShuffleChain_eq_sum (q : ℕ) :
    CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q =
      ∑ s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (q * 2),
        (-1 : ℚ) ^ (s.1.1.val + s.1.2.val - 1) •
          chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex q
            (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s) (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s)) := by
  unfold CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain CycleClassDivisorLocalProofsPart1.ccm17_shuffleChain
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, chainOfSimplex_map]
  rfl

#print axioms CycleClassDivisorLocalProofsPart2.ccm17_complexShuffleChain_eq_sum

/-- The signed shuffle chain has zero differential after projection to the
small relative complex. -/
private theorem ccm17_complexShuffleChain_small_boundary (q : ℕ) :
    ((ccm14_smallRelativeComplex (TopCat.of (Fin (q + 1) → ℂ))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))).d
        (2 + q * 2) (q * 2 + 1)).hom
      (((ccm14_smallProjection (TopCat.of (Fin (q + 1) → ℂ))
        (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
        (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))).f
          (2 + q * 2)).hom (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q)) = 0 := by
  let Y := TopCat.of (Fin (q + 1) → ℂ)
  let S := ccm17_zeroSupport Y 1 (ccm17_head q)
  let T := ccm17_zeroSupport Y q (ccm17_tail q)
  have hcomm := ConcreteCategory.congr_hom
    ((ccm14_smallProjection Y S T).comm (2 + q * 2) (q * 2 + 1))
    (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q)
  rw [show ((ccm14_smallRelativeComplex Y S T).d (2 + q * 2) (q * 2 + 1)).hom
      (((ccm14_smallProjection Y S T).f (2 + q * 2)).hom
        (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q)) =
      ((ccm14_smallProjection Y S T).f (q * 2 + 1)).hom
        ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d
          (2 + q * 2) (q * 2 + 1)).hom (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q)) from hcomm]
  rw [CycleClassDivisorLocalProofsPart2.ccm17_complexShuffleChain_eq_sum]
  simp only [map_sum, map_smul]
  convert ccm17_smallShuffleFace_boundary_sum q using 1
  apply Finset.sum_congr rfl
  intro s _
  rw [ccm17_complexProductSimplex_boundary q _ _ (by omega)]
  simp only [map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

#print axioms ccm17_complexShuffleChain_small_boundary

/-- The explicit projected shuffle chain as a cycle of the small relative
complex, retaining its actual chain representative. -/
def CycleClassDivisorLocalProofsPart2.ccm17_smallShuffleCycle (q : ℕ) :
    LinearMap.ker ((ccm14_smallRelativeComplex (TopCat.of (Fin (q + 1) → ℂ))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))).sc
        (2 + q * 2)).g.hom :=
  ⟨((ccm14_smallProjection (TopCat.of (Fin (q + 1) → ℂ))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))).f
        (2 + q * 2)).hom (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q), by
    have hnext : (ComplexShape.down ℕ).next (2 + q * 2) = q * 2 + 1 :=
      (ComplexShape.down ℕ).next_eq' (by change q * 2 + 1 + 1 = 2 + q * 2; omega)
    change ((ccm14_smallRelativeComplex _ _ _).d (2 + q * 2)
      ((ComplexShape.down ℕ).next (2 + q * 2))).hom _ = 0
    rw [hnext]
    exact ccm17_complexShuffleChain_small_boundary q⟩

#print axioms CycleClassDivisorLocalProofsPart2.ccm17_smallShuffleCycle

/-- A categorical dual cocycle has an explicit kernel representative with
the same cochain and the same cohomology class. -/
private theorem ccm17_dualCycle_representative
    (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ)
    (c : K.linearDualCochainComplex.cycles n) :
    ∃ a : LinearMap.ker (K.sc n).linearDual.g.hom,
      CycleClassDivisorLocalProofsPart1.ccm17_dualClass K n a = K.linearDualCochainComplex.homologyπ n c ∧
      a.1 = K.linearDualCochainComplex.iCycles n c := by
  let T := (K.sc n).linearDual
  let e := HomologicalComplex.linearDualCochainComplexScIso K n
  let w := ShortComplex.cyclesMap e.hom c
  let a := T.moduleCatCyclesIso.hom w
  refine ⟨a, ?_, ?_⟩
  · apply (CycleClassDivisorLocalProofsPart1.ccm17_dualEquiv K n).symm.injective
    simp only [CycleClassDivisorLocalProofsPart1.ccm17_dualClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    change T.moduleCatHomologyClass a =
      ShortComplex.homologyMap e.hom (K.linearDualCochainComplex.homologyπ n c)
    have hπ := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality e.hom) c
    change ShortComplex.homologyMap e.hom
      (K.linearDualCochainComplex.homologyπ n c) = T.homologyπ w at hπ
    rw [hπ]
    have h := ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_π a
    change T.homologyπ (T.moduleCatCyclesIso.inv a) = T.moduleCatHomologyClass a at h
    rw [show T.moduleCatCyclesIso.inv a = w from
      ConcreteCategory.congr_hom T.moduleCatCyclesIso.hom_inv_id w] at h
    exact h.symm
  · have h := ConcreteCategory.congr_hom T.moduleCatCyclesIso_hom_i w
    change a.1 = T.iCycles w at h
    rw [h]
    change (ShortComplex.cyclesMap e.hom ≫ T.iCycles) c = _
    rw [ShortComplex.cyclesMap_i]
    rfl

#print axioms ccm17_dualCycle_representative

/-- The comparison image of the explicit shuffle cycle in relative homology. -/
def CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass (q : ℕ) :
    RelativeHomology ℚ
      (TopPair.ofSubset (X := TopCat.of (Fin (q + 1) → ℂ))
        ((ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q) ⊓
          ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q) :
            Closeds (Fin (q + 1) → ℂ)) : Set (Fin (q + 1) → ℂ))ᶜ) (2 + q * 2) :=
  HomologicalComplex.homologyMap
    (ccm14_relativeComparison (TopCat.of (Fin (q + 1) → ℂ))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))) (2 + q * 2)
    (((ccm14_smallRelativeComplex (TopCat.of (Fin (q + 1) → ℂ))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))).sc
        (2 + q * 2)).moduleCatHomologyClass (CycleClassDivisorLocalProofsPart2.ccm17_smallShuffleCycle q))

#print axioms CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass

/-- The normalized product coclass evaluates to one on the comparison
class of the shuffle cycle. -/
private theorem ccm17_shuffleHomologyClass_evaluation (q : ℕ) :
    let Y := TopCat.of (Fin (q + 1) → ℂ)
    let S := ccm17_zeroSupport Y 1 (ccm17_head q)
    let T := ccm17_zeroSupport Y q (ccm17_tail q)
    relativeCohomologyEquivDualHomology ℚ
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ) (2 + q * 2)
      (ccm15_relativeCup Y S T 2 (q * 2)
        (ccm17_normalClass Y 1 (ccm17_head q))
        (relativeCohomologyMap ℚ (q * 2) (ccm17_normalPair Y q (ccm17_tail q))
          ((Nat.mul_comm q 2).symm ▸ normalizedPointCoclass q)))
      (CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass q) = 1 := by
  dsimp only
  let Y := TopCat.of (Fin (q + 1) → ℂ)
  let S := ccm17_zeroSupport Y 1 (ccm17_head q)
  let T := ccm17_zeroSupport Y q (ccm17_tail q)
  obtain ⟨u, v, hu, hv, he⟩ := CycleClassDivisorLocalProofsPart1.ccm17_normalized_complexShuffle_evaluation q
  obtain ⟨a, ha, ha'⟩ := ccm17_dualCycle_representative
    ((relativeChainFunctor ℚ).obj (puncturedPair ℂ 1)) 2 u
  obtain ⟨b, hb, hb'⟩ := ccm17_dualCycle_representative
    ((relativeChainFunctor ℚ).obj (puncturedPair ℂ q)) (q * 2) v
  unfold ccm17_normalClass
  rw [← hu, ← hv, ← ha, ← hb]
  change relativeCohomologyEquivDualHomology ℚ _ (2 + q * 2)
    (ccm15_relativeCup Y S T 2 (q * 2)
      (HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap
        ((relativeChainFunctor ℚ).map (ccm17_normalPair Y 1 (ccm17_head q)))) 2
        (CycleClassDivisorLocalProofsPart1.ccm17_dualClass _ 2 a))
      (HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap
        ((relativeChainFunctor ℚ).map (ccm17_normalPair Y q (ccm17_tail q)))) (q * 2)
        (CycleClassDivisorLocalProofsPart1.ccm17_dualClass _ (q * 2) b))) _ = 1
  rw [CycleClassDivisorLocalProofsPart1.ccm17_dualClass_naturality, CycleClassDivisorLocalProofsPart1.ccm17_dualClass_naturality]
  unfold CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass
  erw [CycleClassDivisorLocalProofsPart1.ccm17_relativeCup_evaluation_lift Y S T 2 (q * 2) _ _
    (CycleClassDivisorLocalProofsPart2.ccm17_smallShuffleCycle q) (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q) rfl]
  change ccm13_relativeCupLift Y S T 2 (q * 2)
    ((relativeCochainComplexMap ℚ (ccm17_normalPair Y 1 (ccm17_head q))).f 2 a.1)
    ((relativeCochainComplexMap ℚ (ccm17_normalPair Y q (ccm17_tail q))).f (q * 2) b.1)
    (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q) = 1
  rw [ha', hb']
  exact he

#print axioms ccm17_shuffleHomologyClass_evaluation

/-- Degree transport commutes with a relative pullback, cup product, and
evaluation against a homology class. -/
private theorem ccm17_relativeCup_pairing_degree_cast
    (Y : TopCat.{0}) (S T : Closeds Y) (p : ℕ) {P : TopPair.{0}}
    (f : TopPair.ofSubset (T : Set Y)ᶜ ⟶ P) {m n : ℕ} (h : m = n)
    (u : RelativeCohomology ℚ (TopPair.ofSubset (S : Set Y)ᶜ) p)
    (v : RelativeCohomology ℚ P n)
    (z : RelativeHomology ℚ (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ) (p + m)) :
    relativeCohomologyEquivDualHomology ℚ _ (p + m)
      (ccm15_relativeCup Y S T p m u (relativeCohomologyMap ℚ m f (h.symm ▸ v))) z =
    relativeCohomologyEquivDualHomology ℚ _ (p + n)
      (ccm15_relativeCup Y S T p n u (relativeCohomologyMap ℚ n f v))
      ((congrArg (p + ·) h) ▸ z) := by
  subst n
  rfl

#print axioms ccm17_relativeCup_pairing_degree_cast

/-- The cup product appearing in the coordinate statement evaluates
to one on the shuffle homology class in degree two plus twice q. -/
theorem CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass_evaluation_cast (q : ℕ) :
    let Y := TopCat.of (Fin (q + 1) → ℂ)
    let S := ccm17_zeroSupport Y 1 (ccm17_head q)
    let T := ccm17_zeroSupport Y q (ccm17_tail q)
    relativeCohomologyEquivDualHomology ℚ
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ) (2 + 2 * q)
      (ccm15_relativeCup Y S T 2 (2 * q)
        (ccm17_normalClass Y 1 (ccm17_head q))
        (ccm17_normalClass Y q (ccm17_tail q)))
      ((congrArg (2 + ·) (Nat.mul_comm q 2)) ▸ CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass q) = 1 := by
  let Y := TopCat.of (Fin (q + 1) → ℂ)
  let S := ccm17_zeroSupport Y 1 (ccm17_head q)
  let T := ccm17_zeroSupport Y q (ccm17_tail q)
  have h := ccm17_relativeCup_pairing_degree_cast Y S T 2
    (ccm17_normalPair Y q (ccm17_tail q)) (Nat.mul_comm q 2)
    (ccm17_normalClass Y 1 (ccm17_head q)) (normalizedPointCoclass q)
    (CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass q)
  exact h.symm.trans (ccm17_shuffleHomologyClass_evaluation q)

#print axioms CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass_evaluation_cast

/-- Both the shuffle homology class and the normalized coordinate cup product
are nonzero, as witnessed by their unit pairing. -/
private theorem ccm17_shuffleHomologyClass_and_coordinateCup_ne_zero (q : ℕ) :
    CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass q ≠ 0 ∧
      ccm15_relativeCup (TopCat.of (Fin (q + 1) → ℂ))
        (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
        (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q)) 2 (2 * q)
        (ccm17_normalClass (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
        (ccm17_normalClass (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q)) ≠ 0 := by
  constructor
  · intro hz
    have h := ccm17_shuffleHomologyClass_evaluation q
    dsimp only at h
    rw [hz, map_zero] at h
    exact zero_ne_one h
  · intro hz
    have h := CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass_evaluation_cast q
    dsimp only at h
    rw [hz, map_zero, LinearMap.zero_apply] at h
    exact zero_ne_one h

#print axioms ccm17_shuffleHomologyClass_and_coordinateCup_ne_zero

/-- The relative class of an explicit chain whose boundary vanishes in relative chains. -/
def CycleClassDivisorLocalProofsPart2.ccm17_chainClass (P : TopPair.{0}) (n : ℕ)
    (c : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hc : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom c) = 0) :
    RelativeHomology ℚ P n :=
  (((relativeChainFunctor ℚ).obj P).sc n).moduleCatHomologyClass ⟨_, hc⟩

theorem CycleClassDivisorLocalProofsPart2.ccm17_chainClass_congr (P : TopPair.{0}) (n : ℕ)
    (c c' : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hc : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom c) = 0)
    (hc' : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom c') = 0)
    (h : ((relativeChainProjection ℚ P).f n).hom c =
      ((relativeChainProjection ℚ P).f n).hom c') :
    CycleClassDivisorLocalProofsPart2.ccm17_chainClass P n c hc = CycleClassDivisorLocalProofsPart2.ccm17_chainClass P n c' hc' := by
  unfold CycleClassDivisorLocalProofsPart2.ccm17_chainClass
  congr 1
  exact Subtype.ext h

theorem CycleClassDivisorLocalProofsPart2.ccm17_chainClass_map {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (c : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hc : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom c) = 0)
    (hc' : (((relativeChainFunctor ℚ).obj Q).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ Q).f n).hom
        (((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f))
          (ModuleCat.of ℚ ℚ)).f n).hom c)) = 0) :
    relativeHomologyMap ℚ n f (CycleClassDivisorLocalProofsPart2.ccm17_chainClass P n c hc) =
      CycleClassDivisorLocalProofsPart2.ccm17_chainClass Q n (((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f))
          (ModuleCat.of ℚ ℚ)).f n).hom c) hc' := by
  unfold CycleClassDivisorLocalProofsPart2.ccm17_chainClass
  refine (ShortComplex.moduleCatHomologyClass_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) n).map
      ((relativeChainFunctor ℚ).map f)) _).trans ?_
  congr 1
  apply Subtype.ext
  exact ConcreteCategory.congr_hom
    (congrArg (fun g => g.f n)
      (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ) f)) c


private theorem ccm17_chainClass_eq_homologyπ (P : TopPair.{0}) (n : ℕ)
    (c : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hc : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom c) = 0)
    (z : ((relativeChainFunctor ℚ).obj P).cycles n)
    (hz : (((relativeChainFunctor ℚ).obj P).iCycles n).hom z =
      ((relativeChainProjection ℚ P).f n).hom c) :
    CycleClassDivisorLocalProofsPart2.ccm17_chainClass P n c hc = (((relativeChainFunctor ℚ).obj P).homologyπ n).hom z := by
  let S := ((relativeChainFunctor ℚ).obj P).sc n
  have h1 : CycleClassDivisorLocalProofsPart2.ccm17_chainClass P n c hc =
      (S.moduleCatCyclesIso.inv ≫ S.homologyπ).hom ⟨_, hc⟩ := by
    rw [ShortComplex.moduleCatCyclesIso_inv_π]
    rfl
  rw [h1]
  change S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom ⟨_, hc⟩) = S.homologyπ.hom z
  congr 1
  apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
  erw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
  exact hz.symm

theorem CycleClassDivisorLocalProofsPart2.ccm17_standardLocalClass_eq_chainClass (d : ℕ)
    (hc : (((relativeChainFunctor ℚ).obj (puncturedPair ℝ d)).d d
      ((ComplexShape.down ℕ).next d)).hom
      (((relativeChainProjection ℚ (puncturedPair ℝ d)).f d).hom
        (chainOfSimplex ℚ (standardSingularSimplex d))) = 0) :
    standardLocalClass ℚ d =
      CycleClassDivisorLocalProofsPart2.ccm17_chainClass (puncturedPair ℝ d) d
        (chainOfSimplex ℚ (standardSingularSimplex d)) hc := by
  rw [ccm17_chainClass_eq_homologyπ _ _ _ _ ((standardLocalCycle ℚ d).hom 1)]
  · rfl
  · change ((standardLocalCycle ℚ d ≫
      (standardLocalRelativeChainComplex ℚ d).iCycles d).hom) 1 = _
    rw [standardLocalCycle, HomologicalComplex.liftCycles_i]
    rfl

/-- A homotopy of maps of subset pairs from one continuous family. -/
def CycleClassDivisorLocalProofsPart2.ccm17_ofSubsetHomotopy {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    (F : C(unitInterval × X, Y)) (hF : ∀ s, ∀ a ∈ A, F (s, a) ∈ B) :
    TopPair.Homotopy
      (TopPair.ofSubsetHom (TopCat.ofHom ⟨fun x => F (0, x), by fun_prop⟩)
        (fun a ha => hF 0 a ha))
      (TopPair.ofSubsetHom (TopCat.ofHom ⟨fun x => F (1, x), by fun_prop⟩)
        (fun a ha => hF 1 a ha)) where
  fst :=
    { toFun := F
      continuous_toFun := F.continuous
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  snd :=
    { toFun := fun p => ⟨F (p.1, p.2.1), hF p.1 p.2.1 p.2.2⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact F.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  w := rfl

section GenericFaces

variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]

/-- A signed face of a shuffle simplex, read through an arbitrary function of
its two vertex maps. -/
private def ccm17_signedFace
    (F : (Fin (2 + n) → Fin 3) → (Fin (2 + n) → Fin (n + 1)) → M)
    (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) (i : Fin (2 + n + 1)) : M :=
  (-1 : ℚ) ^ (s.1.1.val + s.1.2.val - 1) •
    F (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s (i.succAbove j))
      (fun j => CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s (i.succAbove j))

private theorem ccm17_signedFace_swap_cancel
    (F : (Fin (2 + n) → Fin 3) → (Fin (2 + n) → Fin (n + 1)) → M)
    (hL : ∀ a b (j : Fin 3), (∀ i, a i ≠ j) → F a b = 0)
    (hR : ∀ a b (j : Fin (n + 1)), (∀ i, b i ≠ j) → F a b = 0)
    (k : Fin (n + 1)) (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) (i : Fin (2 + n + 1))
    (hi : i.val = k.val + 1) :
    ccm17_signedFace F s i + ccm17_signedFace F (ccm17_swapShuffle k s) i = 0 := by
  have cancel_first : ∀ (s t : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n), t.1.1.val = s.1.1.val + 1 →
      t.1.2 = s.1.2 → i.val = s.1.1.val + 1 →
      ccm17_signedFace F s i + ccm17_signedFace F t i = 0 := by
    intro s t ha hb hi
    obtain ⟨hl, hr⟩ := ccm17_shuffle_move_first_face s t ha hb i hi
    unfold ccm17_signedFace
    rw [hl, hr, ccm17_shuffle_sign_slide s t (by rw [ha, hb]; omega)]
    simp only [neg_smul, add_neg_cancel]
  have cancel_second : ∀ (s t : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n), t.1.1 = s.1.1 →
      t.1.2.val = s.1.2.val + 1 → i.val = s.1.2.val + 1 →
      ccm17_signedFace F s i + ccm17_signedFace F t i = 0 := by
    intro s t ha hb hi
    obtain ⟨hl, hr⟩ := ccm17_shuffle_move_second_face s t ha hb i hi
    unfold ccm17_signedFace
    rw [hl, hr, ccm17_shuffle_sign_slide s t (by rw [ha, hb]; omega)]
    simp only [neg_smul, add_neg_cancel]
  by_cases ha : s.1.1 = k.castSucc
  · by_cases hb : s.1.2 = k.succ
    · rw [ccm17_swapShuffle_fixed_both k s ha hb]
      have hz : ccm17_signedFace F s i = 0 := by
        unfold ccm17_signedFace
        rw [hL _ _ 1 (ccm17_shuffle_consecutive_left_omit s
          (by simp only [ha, hb, Fin.val_succ, Fin.val_castSucc]) i
          (by simpa only [hb, Fin.val_succ] using hi)), smul_zero]
      rw [hz, add_zero]
    · obtain ⟨hta, htb⟩ := ccm17_swapShuffle_first_forward k s ha hb
      exact cancel_first s _ hta htb (by simpa only [ha, Fin.val_castSucc] using hi)
  by_cases hb : s.1.2 = k.castSucc
  · obtain ⟨hta, htb⟩ := ccm17_swapShuffle_second_forward k s hb
    exact cancel_second s _ hta htb (by simpa only [hb, Fin.val_castSucc] using hi)
  by_cases ha' : s.1.1 = k.succ
  · obtain ⟨hta, htb⟩ := ccm17_swapShuffle_first_backward k s ha'
    have his : i.val = s.1.1.val := by simpa only [ha', Fin.val_succ] using hi
    exact (add_comm _ _).trans (cancel_first _ s hta htb (his.trans hta))
  by_cases hb' : s.1.2 = k.succ
  · obtain ⟨hta, htb⟩ := ccm17_swapShuffle_second_backward k s hb' ha
    have his : i.val = s.1.2.val := by simpa only [hb', Fin.val_succ] using hi
    exact (add_comm _ _).trans (cancel_second _ s hta htb (his.trans htb))
  rw [ccm17_swapShuffle_fixed_disjoint k s ha ha' hb hb']
  have hav : s.1.1.val ≠ k.val := fun h => ha (Fin.ext h)
  have hav' : s.1.1.val ≠ k.val + 1 := fun h => ha' (Fin.ext h)
  have hbv : s.1.2.val ≠ k.val := fun h => hb (Fin.ext h)
  have hbv' : s.1.2.val ≠ k.val + 1 := fun h => hb' (Fin.ext h)
  have hz : ccm17_signedFace F s i = 0 := by
    unfold ccm17_signedFace
    rw [hR _ _ (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s i) (ccm17_shuffle_consecutive_right_omit s i
      (by omega) (by omega) (by omega) (by omega)), smul_zero]
  rw [hz, add_zero]

/-- The alternating sum of all shuffle faces vanishes for any face function that
kills vertex maps omitting a vertex of either factor. -/
private theorem ccm17_signedFace_boundary_sum
    (F : (Fin (2 + n) → Fin 3) → (Fin (2 + n) → Fin (n + 1)) → M)
    (hL : ∀ a b (j : Fin 3), (∀ i, a i ≠ j) → F a b = 0)
    (hR : ∀ a b (j : Fin (n + 1)), (∀ i, b i ≠ j) → F a b = 0) :
    ∑ s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n, ∑ i : Fin (2 + n + 1),
      (-1 : ℚ) ^ i.val • ccm17_signedFace F s i = 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.smul_sum]
  convert smul_zero ((-1 : ℚ) ^ i.val)
  by_cases hi0 : i = 0
  · subst i
    apply Finset.sum_eq_zero
    intro s _
    unfold ccm17_signedFace
    by_cases hs : s.1.1.val = 0
    · rw [hL _ _ 0 (fun j => by
        simpa only [Fin.zero_succAbove] using ccm17_shuffle_first_left_omit s hs j),
        smul_zero]
    · rw [hR _ _ 0 (fun j => by
        simpa only [Fin.zero_succAbove] using ccm17_shuffle_first_right_omit s hs j),
        smul_zero]
  by_cases hil : i = Fin.last (2 + n)
  · subst i
    apply Finset.sum_eq_zero
    intro s _
    unfold ccm17_signedFace
    by_cases hs : s.1.2.val = n + 1
    · rw [hL _ _ (Fin.last 2) (fun j => by
        simpa only [Fin.succAbove_last] using ccm17_shuffle_last_left_omit s hs j),
        smul_zero]
    · rw [hR _ _ (Fin.last n) (fun j => by
        simpa only [Fin.succAbove_last] using ccm17_shuffle_last_right_omit s hs j),
        smul_zero]
  have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
  have hvl : i.val ≠ 2 + n := fun h => hil (Fin.ext h)
  let k : Fin (n + 1) := ⟨i.val - 1, by omega⟩
  have hi : i.val = k.val + 1 := by dsimp [k]; omega
  apply Finset.sum_ninvolution (ccm17_swapShuffle k)
  · intro s
    exact ccm17_signedFace_swap_cancel F hL hR k s i hi
  · intro s hs he
    have h := ccm17_signedFace_swap_cancel F hL hR k s i hi
    rw [he] at h
    have hz : (2 : ℚ) • ccm17_signedFace F s i = 0 := by
      simpa only [two_smul] using h
    exact hs ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  · intro s
    exact Finset.mem_univ _
  · exact ccm17_swapShuffle_involutive k

end GenericFaces


open scoped Simplicial in
open Convexity in
/-- A product affine simplex in real block coordinates, translated by a vector. -/
def CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex (n : ℕ) {m : ℕ}
    (a : Fin (m + 1) → Fin 3) (b : Fin (m + 1) → Fin (n + 1)) (v : Fin (2 + n) → ℝ) :
    (TopCat.toSSet.obj (TopCat.of (Fin (2 + n) → ℝ))) _⦋m⦌ :=
  ((TopCat.of (Fin (2 + n) → ℝ)).toSSetObjEquiv _).symm
    ⟨fun t => Fin.append (standardAffineSimplex 2 (StdSimplex.map a t))
      (standardAffineSimplex n (StdSimplex.map b t)) + v, by
        apply Continuous.add _ continuous_const
        apply continuous_pi
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp only [Fin.append_left]
          fun_prop
        · simp only [Fin.append_right]
          fun_prop⟩

open scoped Simplicial in
private theorem ccm17_realProductSimplex_face (n m : ℕ)
    (a : Fin (m + 2) → Fin 3) (b : Fin (m + 2) → Fin (n + 1)) (v : Fin (2 + n) → ℝ)
    (i : Fin (m + 2)) :
    (TopCat.toSSet.obj (TopCat.of (Fin (2 + n) → ℝ))).δ i
      (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n a b v) =
    CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n (a ∘ i.succAbove) (b ∘ i.succAbove) v := by
  apply ((TopCat.of (Fin (2 + n) → ℝ)).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro t
  change Fin.append
    (standardAffineSimplex 2 (Convexity.StdSimplex.map a (Convexity.StdSimplex.map _ t)))
    (standardAffineSimplex n (Convexity.StdSimplex.map b (Convexity.StdSimplex.map _ t))) + v = _
  rw [← Convexity.StdSimplex.map_comp, ← Convexity.StdSimplex.map_comp]
  rfl

open scoped Simplicial in
/-- A simplex with range in the subspace vanishes in relative chains. -/
theorem CycleClassDivisorLocalProofsPart2.ccm17_relativeProjection_simplex_zero (X : TopCat.{0}) (B : Set X)
    {m : ℕ} (σ : (TopCat.toSSet.obj X) _⦋m⦌)
    (hσ : ∀ t, X.toSSetObjEquiv _ σ t ∈ B) :
    ((relativeChainProjection ℚ (TopPair.ofSubset B)).f m).hom (chainOfSimplex ℚ σ) = 0 := by
  let P := TopPair.ofSubset B
  let τ := (P.snd.toSSetObjEquiv (.op (SimplexCategory.mk m))).symm
    ⟨fun t => ⟨X.toSSetObjEquiv _ σ t, hσ t⟩, by fun_prop⟩
  have hτ : (TopCat.toSSet.map P.map).app _ τ = σ := by
    apply (X.toSSetObjEquiv _).injective
    rfl
  have h := ConcreteCategory.congr_hom
    (iota_subspace_relativeChainProjection ℚ P τ) 1
  rw [hτ] at h
  exact h


/-- The signed shuffle chain in real block coordinates, translated by a vector. -/
def CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain (n : ℕ) (v : Fin (2 + n) → ℝ) :
    ((TopCat.toSSet.obj (TopCat.of (Fin (2 + n) → ℝ))).chainComplex
      (ModuleCat.of ℚ ℚ)).X (2 + n) :=
  ∑ s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n, (-1 : ℚ) ^ (s.1.1.val + s.1.2.val - 1) •
    chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s)
      (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s) v)

open scoped Simplicial in
private theorem ccm17_realProductSimplex_boundary (n k m : ℕ) (h : k = m + 1)
    (a : Fin (k + 1) → Fin 3) (b : Fin (k + 1) → Fin (n + 1)) (v : Fin (2 + n) → ℝ) :
    (((TopCat.toSSet.obj (TopCat.of (Fin (2 + n) → ℝ))).chainComplex
      (ModuleCat.of ℚ ℚ)).d k m).hom
      (chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n a b v)) =
    ∑ i : Fin (k + 1), (-1 : ℚ) ^ i.val • chainOfSimplex ℚ
      (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n
        (fun j : Fin (m + 1) => a (i.succAbove ⟨j.val, by omega⟩))
        (fun j : Fin (m + 1) => b (i.succAbove ⟨j.val, by omega⟩)) v) := by
  subst k
  change boundary ℚ m _ = _
  rw [boundary_chainOfSimplex]
  apply Finset.sum_congr rfl
  intro i _
  rw [ccm17_realProductSimplex_face]
  rfl

/-- The real shuffle chain is a relative cycle for any subspace containing every
product face that omits a vertex of either factor. -/
theorem CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain_cycle (n : ℕ) (v : Fin (2 + n) → ℝ)
    (B : Set (Fin (2 + n) → ℝ))
    (hL : ∀ (a : Fin (n + 1 + 1) → Fin 3) (b : Fin (n + 1 + 1) → Fin (n + 1)) (j : Fin 3),
      (∀ i, a i ≠ j) → ∀ t, (TopCat.of (Fin (2 + n) → ℝ)).toSSetObjEquiv _
        (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n a b v) t ∈ B)
    (hR : ∀ (a : Fin (n + 1 + 1) → Fin 3) (b : Fin (n + 1 + 1) → Fin (n + 1))
      (j : Fin (n + 1)), (∀ i, b i ≠ j) → ∀ t, (TopCat.of (Fin (2 + n) → ℝ)).toSSetObjEquiv _
        (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n a b v) t ∈ B) :
    (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := TopCat.of (Fin (2 + n) → ℝ)) B)).d (2 + n)
      ((ComplexShape.down ℕ).next (2 + n))).hom
      (((relativeChainProjection ℚ (TopPair.ofSubset (X := TopCat.of (Fin (2 + n) → ℝ)) B)).f (2 + n)).hom
        (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n v)) = 0 := by
  let X := TopCat.of (Fin (2 + n) → ℝ)
  let π := relativeChainProjection ℚ (TopPair.ofSubset (X := TopCat.of (Fin (2 + n) → ℝ)) B)
  have hnext : (ComplexShape.down ℕ).next (2 + n) = n + 1 :=
    (ComplexShape.down ℕ).next_eq' (by change n + 1 + 1 = 2 + n; omega)
  rw [hnext]
  have hcomm := ConcreteCategory.congr_hom (π.comm (2 + n) (n + 1))
    (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n v)
  change (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := TopCat.of (Fin (2 + n) → ℝ)) B)).d (2 + n) (n + 1)).hom
    ((π.f (2 + n)).hom (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n v)) =
    (π.f (n + 1)).hom ((((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℚ ℚ)).d (2 + n) (n + 1)).hom
      (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n v)) at hcomm
  rw [hcomm]
  let F : (Fin (2 + n) → Fin 3) → (Fin (2 + n) → Fin (n + 1)) →
      ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := TopCat.of (Fin (2 + n) → ℝ)) B)).X (n + 1) :=
    fun a b => (π.f (n + 1)).hom (chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n
      (fun j : Fin (n + 1 + 1) => a ⟨j.val, by omega⟩)
      (fun j : Fin (n + 1 + 1) => b ⟨j.val, by omega⟩) v))
  have hF := ccm17_signedFace_boundary_sum F
    (fun a b j hj => CycleClassDivisorLocalProofsPart2.ccm17_relativeProjection_simplex_zero X B _
      (hL _ _ j (fun i => hj _)))
    (fun a b j hj => CycleClassDivisorLocalProofsPart2.ccm17_relativeProjection_simplex_zero X B _
      (hR _ _ j (fun i => hj _)))
  unfold CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain
  simp only [map_sum, map_smul]
  convert hF using 1
  apply Finset.sum_congr rfl
  intro s _
  rw [ccm17_realProductSimplex_boundary n _ _ (by omega)]
  simp only [map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold ccm17_signedFace
  exact smul_comm _ _ _

/-- The diagonal head shift used to move the origin into the ordered shuffle simplex. -/
def CycleClassDivisorLocalProofsPart2.ccm17_kappa (n : ℕ) : ℝ := 1 - 1 / (2 * ((n : ℝ) + 1))

theorem CycleClassDivisorLocalProofsPart2.ccm17_kappa_lt_one (n : ℕ) : CycleClassDivisorLocalProofsPart2.ccm17_kappa n < 1 := by
  unfold CycleClassDivisorLocalProofsPart2.ccm17_kappa
  have : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  linarith

theorem CycleClassDivisorLocalProofsPart2.ccm17_kappa_nonneg (n : ℕ) : 0 ≤ CycleClassDivisorLocalProofsPart2.ccm17_kappa n := by
  unfold CycleClassDivisorLocalProofsPart2.ccm17_kappa
  have h1 : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact h1
  linarith

/-- The head translation vector, with zero tail. -/
def CycleClassDivisorLocalProofsPart2.ccm17_headShift (n : ℕ) : Fin (2 + n) → ℝ :=
  Fin.append (fun _ : Fin 2 => CycleClassDivisorLocalProofsPart2.ccm17_kappa n) 0

/-- Points whose translates along the head shift all avoid the origin. -/
def CycleClassDivisorLocalProofsPart2.ccm17_shiftSupport (n : ℕ) : Set (Fin (2 + n) → ℝ) :=
  {x | ∀ s : unitInterval, x + (s : ℝ) • CycleClassDivisorLocalProofsPart2.ccm17_headShift n ≠ 0}

end HodgeLean.Adapters
