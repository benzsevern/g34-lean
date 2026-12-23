module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWord
import HodgeLean.Foundations.Program.PrymParabolicRealization
import HodgeLean.Foundations.Program.G34Native.PrintedRankOneReflection

/-! # Integral closed-word representation target -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
open HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWord

namespace HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWordSpan.Proofs

local notation "C₀" => markedPrintedCover printedCoverBase

local notation "G" => PrintedReflectionGroup
local notation "E" => (hg2_Edge PrintedReflectionGroup 20 →₀ ℤ)

private def travel : Word → G
  | [] => 1
  | (i, inv) :: w => (if inv then ((C₀).root i)⁻¹ else (C₀).root i) * travel w

private theorem travel_append (u v : Word) : travel (u ++ v) = travel u * travel v := by
  induction u with
  | nil => simp only [List.nil_append, travel, one_mul]
  | cons a u ih =>
    obtain ⟨i, inv⟩ := a
    simp only [List.cons_append, travel, ih, mul_assoc]

private theorem chain_append (x : G) (u v : Word) :
    edgeChain x (u ++ v) = edgeChain x u + edgeChain (x * travel u) v := by
  induction u generalizing x with
  | nil => simp only [List.nil_append, travel, edgeChain, mul_one, zero_add]
  | cons a u ih =>
    obtain ⟨i, inv⟩ := a
    simp only [List.cons_append, edgeChain, travel, ih, nextSheet, mul_assoc, add_assoc]

private def undo : Word → Word
  | [] => []
  | (i, inv) :: w => undo w ++ [(i, !inv)]

private theorem travel_undo (w : Word) : travel (undo w) = (travel w)⁻¹ := by
  induction w with
  | nil => simp only [undo, travel, inv_one]
  | cons a w ih =>
    obtain ⟨i, inv⟩ := a
    rw [undo, travel_append, ih]
    change _ = ((if inv then ((C₀).root i)⁻¹ else (C₀).root i) * travel w)⁻¹
    rw [mul_inv_rev]
    cases inv <;> simp only [travel, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, mul_one, inv_inv]

private theorem chain_undo (x : G) (w : Word) :
    edgeChain (x * travel w) (undo w) = -edgeChain x w := by
  induction w generalizing x with
  | nil => simp only [undo, edgeChain, neg_zero]
  | cons a w ih =>
    obtain ⟨i, inv⟩ := a
    rw [travel, ← mul_assoc]
    change edgeChain (nextSheet x (i, inv) * travel w) (undo ((i, inv) :: w)) = _
    rw [undo, chain_append, ih, travel_undo]
    rw [mul_assoc, mul_inv_cancel, mul_one]
    cases inv <;>
      simp only [edgeChain, nextSheet, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, mul_assoc, mul_inv_cancel, inv_mul_cancel, mul_one, add_zero] <;>
      abel

private theorem travel_monodromy (A : AppendixCells) (w : Word) :
    ((C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
      (wordClass w)).unop = travel w := by
  induction w with
  | nil =>
    rw [show wordClass [] = 1 from rfl, map_one, MulOpposite.unop_one, travel]
  | cons a w ih =>
    obtain ⟨i, inv⟩ := a
    have hw : wordClass ((i, inv) :: w) =
        wordClass w * (if inv then (appendixBaseClasses i)⁻¹ else appendixBaseClasses i) := by
      simp [wordClass, BasedCoverSignedWords.eval, List.prod_append]
    rw [hw, map_mul, MulOpposite.unop_mul, ih, travel]
    cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, map_inv, A.monodromy,
      MulOpposite.unop_inv, MulOpposite.unop_op]

private theorem travel_surjective (x : G) : ∃ w : Word, travel w = x := by
  have hgen : Subgroup.closure (Set.range (C₀).root) = ⊤ := by
    rw [(markedPrintedCover_marking printedCoverBase).1]
    exact printedMonodromy_nielsen.2
  have hx : x ∈ Subgroup.closure (Set.range (C₀).root) := by rw [hgen]; trivial
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨[(i, false)], by simp only [travel, Bool.false_eq_true, ↓reduceIte, mul_one]⟩
  | one => exact ⟨[], rfl⟩
  | mul y z _ _ hy hz =>
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨v, rfl⟩ := hz
    exact ⟨u ++ v, travel_append u v⟩
  | inv y _ hy =>
    obtain ⟨u, rfl⟩ := hy
    exact ⟨undo u, travel_undo u⟩

private def closedChains : Submodule ℤ E where
  carrier := {c | ∃ w : Word, travel w = 1 ∧ edgeChain 1 w = c}
  zero_mem' := ⟨[], rfl, rfl⟩
  add_mem' := by
    rintro a b ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u ++ v, by rw [travel_append, hu, hv, one_mul],
      by rw [chain_append, hu, mul_one]⟩
  smul_mem' := by
    rintro n a ⟨u, hu, rfl⟩
    have rep (v : Word) (hv : travel v = 1) (k : ℕ) :
        ∃ w : Word, travel w = 1 ∧ edgeChain 1 w = k • edgeChain 1 v := by
      induction k with
      | zero => exact ⟨[], rfl, by rw [zero_nsmul]; rfl⟩
      | succ k ih =>
        obtain ⟨w, hw, hc⟩ := ih
        exact ⟨w ++ v, by rw [travel_append, hw, hv, one_mul],
          by rw [chain_append, hw, mul_one, hc, succ_nsmul]⟩
    cases n with
    | ofNat k => exact rep u hu k
    | negSucc k =>
      have hv : travel (undo u) = 1 := by rw [travel_undo, hu, inv_one]
      have hc := chain_undo 1 u
      rw [hu, mul_one] at hc
      obtain ⟨w, hw, he⟩ := rep (undo u) hv (k + 1)
      exact ⟨w, hw, by rw [he, hc, smul_neg, negSucc_zsmul]⟩

private abbrev root : Fin 20 → G := (C₀).root

local notation "g" => root
local notation "V" => (hg2_Vert root)
local notation "S" => (LinearMap.range (hg2_bd2 ℤ root) ⊔ closedChains)
local notation "Q" => (Submodule.mkQ S)

private theorem root_product : (List.ofFn g).prod = 1 := by
  change (List.ofFn (C₀).root).prod = 1
  rw [(markedPrintedCover_marking printedCoverBase).1]
  exact printedMonodromy_nielsen.1

private theorem root_inv (i : Fin 20) : (g i)⁻¹ = g i := by
  change ((C₀).root i)⁻¹ = (C₀).root i
  rw [(markedPrintedCover_marking printedCoverBase).1]
  let j : Fin 10 := ⟨i.val / 2, by omega⟩
  change (printedGenerator j)⁻¹ = printedGenerator j
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_two, printedGenerator_sq]

private def f (i : Fin 20) (x : G) : E := Finsupp.single (regularEdge i x) 1
private def e (i : Fin 20) (x : G) : E := Finsupp.single (Sum.inl (i, x)) 1
private def h (i : Fin 20) (x : G) : E := Finsupp.single (Sum.inr (Sum.inr (i, x))) 1

private theorem triangle_in_quotient (t : hg2_Tri G 20 →₀ ℤ) :
    Q (hg2_bd2 ℤ g t) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero S).mpr
  exact (le_sup_left : LinearMap.range (hg2_bd2 ℤ g) ≤ S) ⟨t, rfl⟩

private theorem first_triangle (i : Fin 20) (x : G) :
    Q (h i x) - Q (f i x) + Q (e i x) = 0 := by
  have hb : hg2_bd2 ℤ g (Finsupp.single (Sum.inl (i, x)) 1) =
      h i x - f i x + e i x := by
    simp only [hg2_bd2, LinearMap.add_apply, LinearMap.sub_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, hg2_face0, hg2_face1, hg2_face2, e, f, h, regularEdge]
  have hz := triangle_in_quotient (Finsupp.single (Sum.inl (i, x)) 1)
  rwa [hb, map_add, map_sub] at hz

private theorem second_triangle (i : Fin 20) (x : G) :
    Q (h i (x * (g i)⁻¹)) - Q (f (finRotate 20 i) x) + Q (e i x) = 0 := by
  have hb : hg2_bd2 ℤ g (Finsupp.single (Sum.inr (i, x)) 1) =
      h i (x * (g i)⁻¹) - f (finRotate 20 i) x + e i x := by
    simp only [hg2_bd2, LinearMap.add_apply, LinearMap.sub_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, hg2_face0, hg2_face1, hg2_face2, e, f, h, regularEdge]
  have hz := triangle_in_quotient (Finsupp.single (Sum.inr (i, x)) 1)
  rwa [hb, map_add, map_sub] at hz

private theorem path_value_eq {x : G} {u v : Word} (hu : travel u = x) (hv : travel v = x) :
    Q (edgeChain 1 u) = Q (edgeChain 1 v) := by
  have hw : travel (u ++ undo v) = 1 := by rw [travel_append, travel_undo, hu, hv, mul_inv_cancel]
  have hc : edgeChain 1 (u ++ undo v) = edgeChain 1 u - edgeChain 1 v := by
    rw [chain_append, hu, ← hv, chain_undo, sub_eq_add_neg]
  have hz : Q (edgeChain 1 (u ++ undo v)) = 0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr
      ((le_sup_right : closedChains ≤ S) ⟨u ++ undo v, hw, rfl⟩)
  rw [hc, map_sub] at hz
  exact sub_eq_zero.mp hz

-- choice-def: choose a word reaching the specified sheet; path_value_eq makes its quotient value independent of the word.
private def sheetWord (x : G) : Word := (travel_surjective x).choose

private theorem sheetWord_travel (x : G) : travel (sheetWord x) = x :=
  (travel_surjective x).choose_spec

private def sheetValue (x : G) : E ⧸ S := Q (edgeChain 1 (sheetWord x))

private theorem sheetValue_step (i : Fin 20) (x : G) :
    sheetValue (x * g i) = sheetValue x + Q (f i x) - Q (f (finRotate 20 i) (x * g i)) := by
  have ht : travel (sheetWord x ++ [(i, false)]) = x * g i := by
    simp only [travel_append, sheetWord_travel, travel, Bool.false_eq_true, ↓reduceIte, mul_one]
  have hv := path_value_eq (sheetWord_travel (x * g i)) ht
  change sheetValue (x * g i) = _ at hv
  rw [chain_append, sheetWord_travel] at hv
  simp only [edgeChain, nextSheet, Bool.false_eq_true, ↓reduceIte, add_zero, one_mul] at hv
  change sheetValue (x * g i) =
    Q (edgeChain 1 (sheetWord x) + (f i x - f (finRotate 20 i) (x * g i))) at hv
  rw [map_add, map_sub] at hv
  rw [hv, sheetValue]
  abel

private def otherSheet (i : Fin 20) (x : G) : G := x * (hg2_Q g i)⁻¹

private theorem otherSheet_step (i : Fin 20) (x : G) :
    otherSheet (finRotate 20 i) (x * g i) = otherSheet i x := by
  have ht := (hg2_loop_transport g root_product i x (x * g i)).2 rfl
  exact Sum.inl.inj (Sum.inr.inj ht)

private theorem otherSheet_zero (x : G) : otherSheet 0 x = x := by
  simp [otherSheet, hg2_Q]

private theorem regular_potential (i : Fin 20) (x : G) :
    sheetValue x + Q (f i x) =
      sheetValue (otherSheet i x) + Q (f 0 (otherSheet i x)) := by
  induction i using Fin.induction generalizing x with
  | zero => rw [otherSheet_zero]
  | succ j ih =>
    have hj : finRotate 20 j.castSucc = j.succ := finRotate_of_lt j.isLt
    let y := x * (g j.castSucc)⁻¹
    have hy : y * g j.castSucc = x := by simp [y, mul_assoc]
    have hp := sheetValue_step j.castSucc y
    have ht := otherSheet_step j.castSucc y
    rw [hj, hy] at hp ht
    rw [ht, ← ih y, hp]
    abel

private theorem radial_step (i : Fin 20) (x : G) :
    sheetValue (x * g i) + Q (e i (x * g i)) = sheetValue x + Q (e i x) := by
  have h₁ := first_triangle i x
  have h₂ := second_triangle i (x * g i)
  rw [mul_assoc, mul_inv_cancel, mul_one] at h₂
  have h₃ := sheetValue_step i x
  rw [h₃]
  have hd : (Q (h i x) - Q (f (finRotate 20 i) (x * g i)) + Q (e i (x * g i))) -
      (Q (h i x) - Q (f i x) + Q (e i x)) = 0 := by rw [h₂, h₁, sub_zero]
  apply sub_eq_zero.mp
  rw [← hd]
  abel

private theorem radial_coset {i : Fin 20} {x y : G}
    (hxy : (x : G ⧸ Subgroup.zpowers (g i)) = (y : G ⧸ Subgroup.zpowers (g i))) :
    sheetValue x + Q (e i x) = sheetValue y + Q (e i y) := by
  obtain ⟨n, hn⟩ := QuotientGroup.eq.mp hxy
  change g i ^ n = x⁻¹ * y at hn
  have hy : y = x * (g i) ^ n := by rw [hn, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hy]
  have hs : g i ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = (↑(2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two]
    exact (congrArg (· * g i) (root_inv i)).symm.trans (inv_mul_cancel _)
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [zpow_mul, hs, one_zpow, mul_one]
  · rw [zpow_add, zpow_mul, hs, one_zpow, zpow_one, one_mul]
    exact (radial_step i x).symm

private def vertexValue : V → E ⧸ S
  | Sum.inl x => sheetValue x
  | Sum.inr (Sum.inl x) => sheetValue x + Q (f 0 x)
  | Sum.inr (Sum.inr ⟨i, c⟩) =>
      Quotient.liftOn' c (fun x ↦ sheetValue x + Q (e i x))
        (fun _ _ hx ↦ radial_coset (Quotient.sound' hx))

private theorem edge_value (ε : hg2_Edge G 20) :
    Q (Finsupp.single ε 1) = vertexValue (hg2_tgt g ε) - vertexValue (hg2_src g ε) := by
  rcases ε with ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · change Q (e i x) = sheetValue x + Q (e i x) - sheetValue x
    abel
  · change Q (f i x) =
      sheetValue (otherSheet i x) + Q (f 0 (otherSheet i x)) - sheetValue x
    rw [← regular_potential]
    abel
  · change Q (h i x) =
      sheetValue (otherSheet i x) + Q (f 0 (otherSheet i x)) - (sheetValue x + Q (e i x))
    rw [← regular_potential]
    have ht := first_triangle i x
    apply sub_eq_zero.mp
    rw [← ht]
    abel

private theorem boundary_factors : Q = (Finsupp.linearCombination ℤ vertexValue).comp (hg2_bd1 ℤ g) := by
  apply Finsupp.lhom_ext
  intro ε n
  have hs : Finsupp.single ε n = n • (Finsupp.single ε 1 : E) := by simp
  rw [hs, map_smul, map_smul, edge_value]
  congr 1
  simp [hg2_bd1]

theorem appendix_cellular_class_closed_word_aux (A : AppendixCells) (z : hg2_H1 ℤ (C₀).root) :
    ∃ (w : Word)
      (_hw : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
        (wordClass w) = 1)
      (c : LinearMap.ker (hg2_bd1 ℤ (C₀).root)),
      c.val = edgeChain 1 w ∧ Submodule.Quotient.mk c = z := by
  classical
  induction z using Submodule.Quotient.induction_on with
  | _ c =>
    have hc : Q c.val = 0 := by
      rw [boundary_factors, LinearMap.comp_apply, LinearMap.mem_ker.mp c.property, map_zero]
    obtain ⟨b, hb, d, hd, hbd⟩ :=
      Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero S).mp hc)
    obtain ⟨w, hw, hwd⟩ := (show ∃ w : Word, travel w = 1 ∧ edgeChain 1 w = d from hd)
    have hm : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
        (wordClass w) = 1 :=
      MulOpposite.unop_injective ((travel_monodromy A w).trans hw)
    let c' : LinearMap.ker (hg2_bd1 ℤ g) :=
      ⟨edgeChain 1 w, LinearMap.mem_ker.mpr (appendix_closed_word_boundary A w hm)⟩
    refine ⟨w, hm, c', rfl, ?_⟩
    rw [Submodule.Quotient.eq]
    change edgeChain 1 w - c.val ∈ LinearMap.range (hg2_bd2 ℤ g)
    rw [hwd, ← hbd, show d - (b + d) = -b by abel]
    exact Submodule.neg_mem _ hb

#print axioms appendix_cellular_class_closed_word_aux

end HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWordSpan.Proofs
