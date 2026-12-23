module

public import HodgeLean.Foundations.Library.BaseChange.KoszulContractionStepsDefs
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Data.Fintype.Powerset

/-! # The Koszul contraction of commuting maps

`koszulComplexContractible_holds`: the body of `KoszulComplexContractible`. The summands of term
`j` are labelled by the `j`-element subsets of `Fin (n + 1)` (`subsetLabel`); the differential has
entry `(-1)^{#{m ∈ S | m < a}} xₐ` from `S` to `S ∪ {a}` (`koszulEntry`), and under an additive
functor `F` that makes `xₗ` invertible the contraction has entry `(-1)^{…} F (xₗ)⁻¹` from `S ∪ {l}`
to `S` (`contractionEntry`). Morphisms between the biproducts are compared entrywise
(`eq_of_entries`, `entry_comp`, `entry_matrix`), so the identities reduce to sums over subsets.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

open HodgeLean.Foundations.Library.BaseChange.KoszulContractionSteps (KoszulComplexContractible)

namespace HodgeLean.Foundations.Library.BaseChange.KoszulComplexContraction

universe v u v' u'

/-! ## Signs -/

section Signs

variable {n : ℕ}

/-- The Koszul sign of adding `a` to `S`: `-1` to the number of elements of `S` below `a`. -/
def koszulSign (a : Fin (n + 1)) (S : Finset (Fin (n + 1))) : ℤ :=
  (-1) ^ (S.filter (· < a)).card

theorem koszulSign_mul_self (a : Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    koszulSign a S * koszulSign a S = 1 := by
  unfold koszulSign
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem koszulSign_insert {a b : Fin (n + 1)} {S : Finset (Fin (n + 1))} (hb : b ∉ S) :
    koszulSign a (insert b S) = (if b < a then -1 else 1) * koszulSign a S := by
  unfold koszulSign
  by_cases h : b < a
  · have hb' : b ∉ S.filter (· < a) := fun hm => hb (Finset.mem_filter.mp hm).1
    simp only [Finset.filter_insert, h, ↓reduceIte, Finset.card_insert_of_notMem hb', pow_succ]
    ring
  · simp only [Finset.filter_insert, h, ↓reduceIte, one_mul]

theorem koszulSign_swap {a b : Fin (n + 1)} {S : Finset (Fin (n + 1))} (hab : a ≠ b)
    (ha : a ∉ S) (hb : b ∉ S) :
    koszulSign a S * koszulSign b (insert a S) =
      -(koszulSign b S * koszulSign a (insert b S)) := by
  rw [koszulSign_insert ha, koszulSign_insert hb]
  rcases Ne.lt_or_gt hab with h | h
  · simp only [h, ↓reduceIte, lt_asymm h]
    ring
  · simp only [h, ↓reduceIte, lt_asymm h]
    ring

theorem koszulSign_swap' {a l : Fin (n + 1)} {S : Finset (Fin (n + 1))} (hal : a ≠ l)
    (ha : a ∉ S) (hl : l ∉ S) :
    koszulSign l S * koszulSign a S =
      -(koszulSign a (insert l S) * koszulSign l (insert a S)) := by
  rw [koszulSign_insert hl, koszulSign_insert ha]
  rcases Ne.lt_or_gt hal with h | h
  · simp only [h, ↓reduceIte, lt_asymm h]
    ring
  · simp only [h, ↓reduceIte, lt_asymm h]
    ring

theorem notMem_and_eq_insert_iff {l : Fin (n + 1)} {S T : Finset (Fin (n + 1))} :
    (l ∉ S ∧ T = insert l S) ↔ (S = T.erase l ∧ l ∈ T) := by
  constructor
  · rintro ⟨hl, rfl⟩
    exact ⟨(Finset.erase_insert hl).symm, Finset.mem_insert_self l S⟩
  · rintro ⟨rfl, hl⟩
    exact ⟨Finset.notMem_erase l T, (Finset.insert_erase hl).symm⟩

end Signs

theorem sum_ite_eq_and {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M] (x₀ : α)
    (P : α → Prop) [DecidablePred P] (c : α → M) :
    ∑ x, (if x = x₀ ∧ P x then c x else 0) = if P x₀ then c x₀ else 0 := by
  rw [Finset.sum_eq_single x₀]
  · exact if_congr (and_iff_right rfl) rfl rfl
  · intro x _ hx
    exact ite_eq_right fun h => hx h.1
  · intro h
    exact absurd (Finset.mem_univ x₀) h

/-! ## Koszul and contraction entries -/

section Entries

variable {D : Type u} [Category.{v} D] [Preadditive D] {n : ℕ}

/-- Entry `S → T` of the Koszul differential of `y`: `koszulSign a S • y a` if `T = S ∪ {a}`
with `a ∉ S`, and `0` otherwise. -/
def koszulEntry {X Y : D} (y : Fin (n + 1) → (X ⟶ Y)) (S T : Finset (Fin (n + 1))) : X ⟶ Y :=
  ∑ a, if a ∉ S ∧ T = insert a S then koszulSign a S • y a else 0

/-- Entry `T → S` of the contraction by `z` in the direction `l`: `koszulSign l S • z` if
`T = S ∪ {l}` with `l ∉ S`, and `0` otherwise. -/
def contractionEntry {X Y : D} (l : Fin (n + 1)) (z : Y ⟶ X) (T S : Finset (Fin (n + 1))) :
    Y ⟶ X :=
  if l ∉ S ∧ T = insert l S then koszulSign l S • z else 0

theorem koszulEntry_eq_zero {X Y : D} (y : Fin (n + 1) → (X ⟶ Y)) {S T : Finset (Fin (n + 1))}
    (h : T.card ≠ S.card + 1) : koszulEntry y S T = 0 := by
  unfold koszulEntry
  refine Finset.sum_eq_zero fun a _ => ite_eq_right ?_
  rintro ⟨ha, rfl⟩
  exact h (Finset.card_insert_of_notMem ha)

theorem contractionEntry_eq_zero {X Y : D} (l : Fin (n + 1)) (z : Y ⟶ X)
    {T S : Finset (Fin (n + 1))} (h : T.card ≠ S.card + 1) : contractionEntry l z T S = 0 := by
  unfold contractionEntry
  refine ite_eq_right ?_
  rintro ⟨hl, rfl⟩
  exact h (Finset.card_insert_of_notMem hl)

theorem koszulEntry_comp_eq_zero {X Y W : D} (y : Fin (n + 1) → (X ⟶ Y))
    {S T : Finset (Fin (n + 1))} (h : T.card ≠ S.card + 1) (g : Y ⟶ W) :
    koszulEntry y S T ≫ g = 0 := by
  rw [koszulEntry_eq_zero y h, Limits.zero_comp]

theorem contractionEntry_comp_eq_zero {X Y W : D} (l : Fin (n + 1)) (z : Y ⟶ X)
    {T S : Finset (Fin (n + 1))} (h : T.card ≠ S.card + 1) (g : X ⟶ W) :
    contractionEntry l z T S ≫ g = 0 := by
  rw [contractionEntry_eq_zero l z h, Limits.zero_comp]

theorem koszulPair_add_swap {X Y Z : D} (y : Fin (n + 1) → (X ⟶ Y))
    (y' : Fin (n + 1) → (Y ⟶ Z)) (hcomm : ∀ a b, y a ≫ y' b = y b ≫ y' a)
    (S U : Finset (Fin (n + 1))) (a b : Fin (n + 1)) :
    ((if a ∉ S ∧ b ∉ insert a S ∧ U = insert b (insert a S) then
        (koszulSign a S * koszulSign b (insert a S)) • (y a ≫ y' b) else 0) +
      if b ∉ S ∧ a ∉ insert b S ∧ U = insert a (insert b S) then
        (koszulSign b S * koszulSign a (insert b S)) • (y b ≫ y' a) else 0) = 0 := by
  by_cases hab : a = b
  · subst b
    have hn : ¬(a ∉ S ∧ a ∉ insert a S ∧ U = insert a (insert a S)) :=
      fun h => h.2.1 (Finset.mem_insert_self a S)
    rw [ite_eq_right hn, add_zero]
  · by_cases h : a ∉ S ∧ b ∉ insert a S ∧ U = insert b (insert a S)
    · have hb : b ∉ S := fun hb => h.2.1 (Finset.mem_insert_of_mem hb)
      have h' : b ∉ S ∧ a ∉ insert b S ∧ U = insert a (insert b S) := by
        refine ⟨hb, ?_, h.2.2.trans (Finset.insert_comm b a S)⟩
        rw [Finset.mem_insert, not_or]
        exact ⟨hab, h.1⟩
      rw [ite_eq_left h, ite_eq_left h', koszulSign_swap hab h.1 hb, hcomm a b, neg_zsmul, neg_add_cancel]
    · have h' : ¬(b ∉ S ∧ a ∉ insert b S ∧ U = insert a (insert b S)) := by
        rintro ⟨hb, ha, hU⟩
        refine h ⟨fun ha' => ha (Finset.mem_insert_of_mem ha'), ?_,
          hU.trans (Finset.insert_comm a b S)⟩
        rw [Finset.mem_insert, not_or]
        exact ⟨Ne.symm hab, hb⟩
      rw [ite_eq_right h, ite_eq_right h', add_zero]

/-- The Koszul differential squares to zero entrywise. -/
theorem koszulEntry_comp_koszulEntry {X Y Z : D} (y : Fin (n + 1) → (X ⟶ Y))
    (y' : Fin (n + 1) → (Y ⟶ Z)) (hcomm : ∀ a b, y a ≫ y' b = y b ≫ y' a)
    (S U : Finset (Fin (n + 1))) :
    ∑ T, koszulEntry y S T ≫ koszulEntry y' T U = 0 := by
  have hexp : ∀ T, koszulEntry y S T ≫ koszulEntry y' T U =
      ∑ a, ∑ b, if T = insert a S ∧ (a ∉ S ∧ b ∉ T ∧ U = insert b T) then
        (koszulSign a S * koszulSign b T) • (y a ≫ y' b) else 0 := by
    intro T
    unfold koszulEntry
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : a ∉ S ∧ T = insert a S
    · by_cases h2 : b ∉ T ∧ U = insert b T
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1.2 (And.intro h1.1 h2)),
          Preadditive.zsmul_comp, Preadditive.comp_zsmul, mul_zsmul]
      · rw [ite_eq_left h1, ite_eq_right h2, Limits.comp_zero]
        exact Eq.symm (ite_eq_right fun h => h2 h.2.2)
    · rw [ite_eq_right h1, Limits.zero_comp]
      exact Eq.symm (ite_eq_right fun h => h1 ⟨h.2.1, h.1⟩)
  rw [Finset.sum_congr rfl fun T _ => hexp T, Finset.sum_comm]
  have hcollapse : ∀ a, ∑ T, ∑ b, (if T = insert a S ∧ (a ∉ S ∧ b ∉ T ∧ U = insert b T) then
        (koszulSign a S * koszulSign b T) • (y a ≫ y' b) else 0) =
      ∑ b, if a ∉ S ∧ b ∉ insert a S ∧ U = insert b (insert a S) then
        (koszulSign a S * koszulSign b (insert a S)) • (y a ≫ y' b) else 0 := by
    intro a
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => sum_ite_eq_and (insert a S)
      (fun T => a ∉ S ∧ b ∉ T ∧ U = insert b T)
      (fun T => (koszulSign a S * koszulSign b T) • (y a ≫ y' b))
  rw [Finset.sum_congr rfl fun a _ => hcollapse a, ← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution (fun p => (p.2, p.1))
    (fun p => koszulPair_add_swap y y' hcomm S U p.1 p.2) ?_ (fun _ => Finset.mem_univ _)
    (fun _ => rfl)
  rintro ⟨a, b⟩ hne heq
  apply hne
  have hab : b = a := congrArg Prod.fst heq
  subst b
  exact ite_eq_right fun h => h.2.1 (Finset.mem_insert_self a S)

/-- The summand of `contraction ≫ differential` at the direction `a`. -/
def contractA {X Y : D} (l : Fin (n + 1)) (z : Y ⟶ X) (y : Fin (n + 1) → (X ⟶ Y))
    (T T' : Finset (Fin (n + 1))) (a : Fin (n + 1)) : Y ⟶ Y :=
  if l ∈ T ∧ a ∉ T.erase l ∧ T' = insert a (T.erase l) then
    (koszulSign l (T.erase l) * koszulSign a (T.erase l)) • (z ≫ y a) else 0

/-- The summand of `differential ≫ contraction` at the direction `a`. -/
def contractB {Y Z : D} (l : Fin (n + 1)) (y' : Fin (n + 1) → (Y ⟶ Z)) (z' : Z ⟶ Y)
    (T T' : Finset (Fin (n + 1))) (a : Fin (n + 1)) : Y ⟶ Y :=
  if a ∉ T ∧ l ∉ T' ∧ insert a T = insert l T' then
    (koszulSign a T * koszulSign l T') • (y' a ≫ z') else 0

theorem sum_contractionEntry_comp_koszulEntry {X Y : D} (l : Fin (n + 1)) (z : Y ⟶ X)
    (y : Fin (n + 1) → (X ⟶ Y)) (T T' : Finset (Fin (n + 1))) :
    ∑ S, contractionEntry l z T S ≫ koszulEntry y S T' = ∑ a, contractA l z y T T' a := by
  have hexp : ∀ S, contractionEntry l z T S ≫ koszulEntry y S T' =
      ∑ a, if S = T.erase l ∧ (l ∈ T ∧ a ∉ S ∧ T' = insert a S) then
        (koszulSign l S * koszulSign a S) • (z ≫ y a) else 0 := by
    intro S
    unfold contractionEntry koszulEntry
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : l ∉ S ∧ T = insert l S
    · have h1' := notMem_and_eq_insert_iff.mp h1
      by_cases h2 : a ∉ S ∧ T' = insert a S
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1'.1 (And.intro h1'.2 h2)),
          Preadditive.zsmul_comp, Preadditive.comp_zsmul, mul_zsmul]
      · rw [ite_eq_left h1, ite_eq_right h2, Limits.comp_zero]
        exact Eq.symm (ite_eq_right fun h => h2 h.2.2)
    · rw [ite_eq_right h1, Limits.zero_comp]
      exact Eq.symm (ite_eq_right fun h => h1 (notMem_and_eq_insert_iff.mpr ⟨h.1, h.2.1⟩))
  rw [Finset.sum_congr rfl fun S _ => hexp S, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => sum_ite_eq_and (T.erase l)
    (fun S => l ∈ T ∧ a ∉ S ∧ T' = insert a S)
    (fun S => (koszulSign l S * koszulSign a S) • (z ≫ y a))

theorem sum_koszulEntry_comp_contractionEntry {Y Z : D} (l : Fin (n + 1))
    (y' : Fin (n + 1) → (Y ⟶ Z)) (z' : Z ⟶ Y) (T T' : Finset (Fin (n + 1))) :
    ∑ U, koszulEntry y' T U ≫ contractionEntry l z' U T' = ∑ a, contractB l y' z' T T' a := by
  have hexp : ∀ U, koszulEntry y' T U ≫ contractionEntry l z' U T' =
      ∑ a, if U = insert a T ∧ (a ∉ T ∧ l ∉ T' ∧ U = insert l T') then
        (koszulSign a T * koszulSign l T') • (y' a ≫ z') else 0 := by
    intro U
    unfold contractionEntry koszulEntry
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : a ∉ T ∧ U = insert a T
    · by_cases h2 : l ∉ T' ∧ U = insert l T'
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1.2 (And.intro h1.1 h2)),
          Preadditive.zsmul_comp, Preadditive.comp_zsmul, mul_zsmul]
      · rw [ite_eq_left h1, ite_eq_right h2, Limits.comp_zero]
        exact Eq.symm (ite_eq_right fun h => h2 h.2.2)
    · rw [ite_eq_right h1, Limits.zero_comp]
      exact Eq.symm (ite_eq_right fun h => h1 ⟨h.2.1, h.1⟩)
  rw [Finset.sum_congr rfl fun U _ => hexp U, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => sum_ite_eq_and (insert a T)
    (fun U => a ∉ T ∧ l ∉ T' ∧ U = insert l T')
    (fun _ => (koszulSign a T * koszulSign l T') • (y' a ≫ z'))

theorem contractA_self {X Y : D} (l : Fin (n + 1)) (z : Y ⟶ X) (y : Fin (n + 1) → (X ⟶ Y))
    (hzy : z ≫ y l = 𝟙 Y) (T : Finset (Fin (n + 1))) (a : Fin (n + 1)) :
    contractA l z y T T a = if l ∈ T ∧ a = l then 𝟙 Y else 0 := by
  unfold contractA
  by_cases h : l ∈ T ∧ a = l
  · obtain ⟨hl, hal⟩ := h
    subst a
    rw [ite_eq_left (And.intro hl (And.intro (Finset.notMem_erase l T) (Finset.insert_erase hl).symm)),
      ite_eq_left (And.intro hl rfl), koszulSign_mul_self, one_zsmul, hzy]
  · rw [ite_eq_right h]
    refine ite_eq_right ?_
    rintro ⟨hl, ha, hT⟩
    have hal : a = l := by
      by_contra hal
      have hm := Finset.mem_insert_self a (T.erase l)
      rw [← hT] at hm
      exact ha (Finset.mem_erase.mpr ⟨hal, hm⟩)
    exact h ⟨hl, hal⟩

theorem contractB_self {Y Z : D} (l : Fin (n + 1)) (y' : Fin (n + 1) → (Y ⟶ Z)) (z' : Z ⟶ Y)
    (hyz : y' l ≫ z' = 𝟙 Y) (T : Finset (Fin (n + 1))) (a : Fin (n + 1)) :
    contractB l y' z' T T a = if l ∉ T ∧ a = l then 𝟙 Y else 0 := by
  unfold contractB
  by_cases h : l ∉ T ∧ a = l
  · obtain ⟨hl, hal⟩ := h
    subst a
    rw [ite_eq_left (And.intro hl (And.intro hl rfl)), ite_eq_left (And.intro hl rfl), koszulSign_mul_self,
      one_zsmul, hyz]
  · rw [ite_eq_right h]
    refine ite_eq_right ?_
    rintro ⟨ha, hl, hins⟩
    have hm := Finset.mem_insert_self a T
    rw [hins, Finset.mem_insert] at hm
    rcases hm with hal | haT
    · exact h ⟨hl, hal⟩
    · exact ha haT

theorem contractA_add_contractB_self {X Y Z : D} (l : Fin (n + 1)) (z : Y ⟶ X)
    (y : Fin (n + 1) → (X ⟶ Y)) (y' : Fin (n + 1) → (Y ⟶ Z)) (z' : Z ⟶ Y)
    (hzy : z ≫ y l = 𝟙 Y) (hyz : y' l ≫ z' = 𝟙 Y) (T : Finset (Fin (n + 1)))
    (a : Fin (n + 1)) :
    contractA l z y T T a + contractB l y' z' T T a = if a = l then 𝟙 Y else 0 := by
  rw [contractA_self l z y hzy, contractB_self l y' z' hyz]
  by_cases hal : a = l
  · by_cases hl : l ∈ T
    · rw [ite_eq_left (And.intro hl hal), ite_eq_right (fun h : l ∉ T ∧ a = l => h.1 hl), add_zero,
        ite_eq_left hal]
    · rw [ite_eq_right (fun h : l ∈ T ∧ a = l => hl h.1), ite_eq_left (And.intro hl hal), zero_add,
        ite_eq_left hal]
  · rw [ite_eq_right (fun h : l ∈ T ∧ a = l => hal h.2), ite_eq_right (fun h : l ∉ T ∧ a = l => hal h.2),
      add_zero, ite_eq_right hal]

theorem sum_contractA_self {X Y : D} (l : Fin (n + 1)) (z : Y ⟶ X)
    (y : Fin (n + 1) → (X ⟶ Y)) (hzy : z ≫ y l = 𝟙 Y) {T : Finset (Fin (n + 1))}
    (hl : l ∈ T) : ∑ a, contractA l z y T T a = 𝟙 Y := by
  rw [Finset.sum_eq_single l]
  · rw [contractA_self l z y hzy, ite_eq_left (And.intro hl rfl)]
  · intro b _ hb
    rw [contractA_self l z y hzy, ite_eq_right (fun h : l ∈ T ∧ b = l => hb h.2)]
  · intro h
    exact absurd (Finset.mem_univ l) h

theorem sum_contractB_self {Y Z : D} (l : Fin (n + 1)) (y' : Fin (n + 1) → (Y ⟶ Z))
    (z' : Z ⟶ Y) (hyz : y' l ≫ z' = 𝟙 Y) {T : Finset (Fin (n + 1))} (hl : l ∉ T) :
    ∑ a, contractB l y' z' T T a = 𝟙 Y := by
  rw [Finset.sum_eq_single l]
  · rw [contractB_self l y' z' hyz, ite_eq_left (And.intro hl rfl)]
  · intro b _ hb
    rw [contractB_self l y' z' hyz, ite_eq_right (fun h : l ∉ T ∧ b = l => hb h.2)]
  · intro h
    exact absurd (Finset.mem_univ l) h

theorem contractA_add_contractB_of_ne {X Y Z : D} (l : Fin (n + 1)) (z : Y ⟶ X)
    (y : Fin (n + 1) → (X ⟶ Y)) (y' : Fin (n + 1) → (Y ⟶ Z)) (z' : Z ⟶ Y)
    {T T' : Finset (Fin (n + 1))} (hTT : T ≠ T') (a : Fin (n + 1))
    (hcomm : z ≫ y a = y' a ≫ z') :
    contractA l z y T T' a + contractB l y' z' T T' a = 0 := by
  unfold contractA contractB
  by_cases hA : l ∈ T ∧ a ∉ T.erase l ∧ T' = insert a (T.erase l)
  · have hal : a ≠ l := by
      intro hal
      apply hTT
      have h2 := hA.2.2
      rw [hal, Finset.insert_erase hA.1] at h2
      exact h2.symm
    have haT : a ∉ T := fun h => hA.2.1 (Finset.mem_erase.mpr ⟨hal, h⟩)
    have hlS : l ∉ T.erase l := Finset.notMem_erase l T
    have hB : a ∉ T ∧ l ∉ T' ∧ insert a T = insert l T' := by
      refine ⟨haT, ?_, ?_⟩
      · rw [hA.2.2, Finset.mem_insert, not_or]
        exact ⟨Ne.symm hal, hlS⟩
      · rw [hA.2.2, Finset.insert_comm, Finset.insert_erase hA.1]
    rw [ite_eq_left hA, ite_eq_left hB, koszulSign_swap' hal hA.2.1 hlS, Finset.insert_erase hA.1,
      ← hA.2.2, hcomm, neg_zsmul, neg_add_cancel]
  · have hB : ¬(a ∉ T ∧ l ∉ T' ∧ insert a T = insert l T') := by
      rintro ⟨haT, hlT', hins⟩
      have hal : a ≠ l := by
        intro hal
        apply hTT
        rw [hal] at hins haT
        rw [← Finset.erase_insert haT, hins, Finset.erase_insert hlT']
      apply hA
      have hlT : l ∈ T := by
        have hm := Finset.mem_insert_self l T'
        rw [← hins, Finset.mem_insert] at hm
        exact hm.resolve_left (Ne.symm hal)
      refine ⟨hlT, fun h => haT (Finset.mem_of_mem_erase h), ?_⟩
      rw [← Finset.erase_insert hlT', ← hins, Finset.erase_insert_of_ne hal]
    rw [ite_eq_right hA, ite_eq_right hB, add_zero]

omit [Preadditive D] in
/-- With `f` and `g` invertible and `f ≫ g' = f' ≫ g`, `f⁻¹ ≫ f' = g' ≫ g⁻¹`. -/
theorem inv_comp_eq_comp_inv {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f] [IsIso g]
    (f' : X ⟶ Y) (g' : Y ⟶ Z) (h : f ≫ g' = f' ≫ g) : inv f ≫ f' = g' ≫ inv g := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

end Entries

/-! ## Entrywise comparison of morphisms between finite biproduct presentations -/

section Matrix

variable {D : Type u} [Category.{v} D] [Preadditive D]

theorem eq_of_entries {α β : Type*} [Fintype α] [Fintype β] {P Q X Y : D}
    (iP : α → (X ⟶ P)) (pP : α → (P ⟶ X)) (iQ : β → (Y ⟶ Q)) (pQ : β → (Q ⟶ Y))
    (hP : ∑ a, pP a ≫ iP a = 𝟙 P) (hQ : ∑ b, pQ b ≫ iQ b = 𝟙 Q) {f g : P ⟶ Q}
    (h : ∀ a b, iP a ≫ f ≫ pQ b = iP a ≫ g ≫ pQ b) : f = g := by
  have key : ∀ k : P ⟶ Q, k = ∑ b, ∑ a, pP a ≫ (iP a ≫ k ≫ pQ b) ≫ iQ b := by
    intro k
    calc k = (∑ a, pP a ≫ iP a) ≫ k ≫ ∑ b, pQ b ≫ iQ b := by
          rw [hP, hQ, Category.id_comp, Category.comp_id]
      _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [key f, key g]
  simp only [h]

theorem entry_comp {β : Type*} [Fintype β] {P Q R X Y Z : D} (iQ : β → (Y ⟶ Q))
    (pQ : β → (Q ⟶ Y)) (hQ : ∑ b, pQ b ≫ iQ b = 𝟙 Q) (u : X ⟶ P) (f : P ⟶ Q) (g : Q ⟶ R)
    (w : R ⟶ Z) :
    u ≫ (f ≫ g) ≫ w = ∑ b, (u ≫ f ≫ pQ b) ≫ (iQ b ≫ g ≫ w) := by
  calc u ≫ (f ≫ g) ≫ w = u ≫ (f ≫ (∑ b, pQ b ≫ iQ b) ≫ g) ≫ w := by
        rw [hQ, Category.id_comp]
    _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]

theorem entry_matrix {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {P Q X Y : D} (iP : α → (X ⟶ P)) (pP : α → (P ⟶ X)) (iQ : β → (Y ⟶ Q))
    (pQ : β → (Q ⟶ Y)) (hP : ∀ a a', iP a ≫ pP a' = if a = a' then 𝟙 X else 0)
    (hQ : ∀ b b', iQ b ≫ pQ b' = if b = b' then 𝟙 Y else 0) (M : α → β → (X ⟶ Y))
    (a : α) (b : β) :
    iP a ≫ (∑ a', ∑ b', pP a' ≫ M a' b' ≫ iQ b') ≫ pQ b = M a b := by
  have key : ∀ a' b', iP a ≫ (pP a' ≫ M a' b' ≫ iQ b') ≫ pQ b =
      if b' = b then (if a = a' then M a' b' else 0) else 0 := by
    intro a' b'
    rw [Category.assoc, Category.assoc, ← Category.assoc (iP a), hP, hQ]
    by_cases ha : a = a' <;> by_cases hb : b' = b <;> simp [ha, hb]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, key, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Matrix

/-! ## Subset labels of the summands -/

section Labels

/-- The `j`-element subsets of `Fin (n + 1)` are counted by `C(n + 1, j)`. -/
-- choice-def: any labelling works; consumers cite subsetLabel_card/_injective, sum_subsetLabel
def subsetEquiv (n j : ℕ) :
    {S : Finset (Fin (n + 1)) // S.card = j} ≃ Fin (Nat.choose (n + 1) j) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

/-- The subset labelling the summand `a` of term `j`. -/
def subsetLabel (n j : ℕ) (a : Fin (Nat.choose (n + 1) j)) : Finset (Fin (n + 1)) :=
  ((subsetEquiv n j).symm a).1

theorem subsetLabel_card (n j : ℕ) (a : Fin (Nat.choose (n + 1) j)) :
    (subsetLabel n j a).card = j :=
  ((subsetEquiv n j).symm a).2

theorem subsetLabel_injective (n j : ℕ) : Function.Injective (subsetLabel n j) :=
  fun _ _ h => (subsetEquiv n j).symm.injective (Subtype.ext h)

theorem sum_subsetLabel {M : Type*} [AddCommMonoid M] (n j : ℕ)
    (f : Finset (Fin (n + 1)) → M) (hf : ∀ S : Finset (Fin (n + 1)), S.card ≠ j → f S = 0) :
    ∑ a, f (subsetLabel n j a) = ∑ S, f S := by
  have h1 : ∑ a, f (subsetLabel n j a) =
      ∑ T : {S : Finset (Fin (n + 1)) // S.card = j}, f T.1 :=
    (subsetEquiv n j).symm.sum_comp (fun T => f T.1)
  have h2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => S.card = j), f S =
      ∑ T : {S : Finset (Fin (n + 1)) // S.card = j}, f T.1 :=
    Finset.sum_subtype _ (fun S => by simp) f
  have h3 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => S.card = j), f S =
      ∑ S, f S :=
    Finset.sum_filter_of_ne fun S _ hS => by
      by_contra h
      exact hS (hf S h)
  rw [h1, ← h2, h3]

end Labels

/-! ## Homotopy identities from entries -/

section Assembly

variable {D : Type u} [Category.{v} D] [Preadditive D] {n : ℕ}

theorem comp_eq_zero_of_entries {P Q R X Y Z : D} (j : ℕ)
    (iP : Fin (Nat.choose (n + 1) j) → (X ⟶ P)) (pP : Fin (Nat.choose (n + 1) j) → (P ⟶ X))
    (iQ : Fin (Nat.choose (n + 1) (j + 1)) → (Y ⟶ Q))
    (pQ : Fin (Nat.choose (n + 1) (j + 1)) → (Q ⟶ Y))
    (iR : Fin (Nat.choose (n + 1) (j + 1 + 1)) → (Z ⟶ R))
    (pR : Fin (Nat.choose (n + 1) (j + 1 + 1)) → (R ⟶ Z))
    (hP : ∑ a, pP a ≫ iP a = 𝟙 P) (hQ : ∑ b, pQ b ≫ iQ b = 𝟙 Q)
    (hR : ∑ c, pR c ≫ iR c = 𝟙 R)
    (y : Fin (n + 1) → (X ⟶ Y)) (y' : Fin (n + 1) → (Y ⟶ Z))
    (hcomm : ∀ a b, y a ≫ y' b = y b ≫ y' a) (f : P ⟶ Q) (g : Q ⟶ R)
    (hf : ∀ a b, iP a ≫ f ≫ pQ b = koszulEntry y (subsetLabel n j a) (subsetLabel n (j + 1) b))
    (hg : ∀ a b, iQ a ≫ g ≫ pR b =
      koszulEntry y' (subsetLabel n (j + 1) a) (subsetLabel n (j + 1 + 1) b)) :
    f ≫ g = 0 := by
  refine eq_of_entries iP pP iR pR hP hR fun a c => ?_
  rw [entry_comp iQ pQ hQ, Limits.zero_comp, Limits.comp_zero]
  simp only [hf, hg]
  exact (sum_subsetLabel n (j + 1) (fun T => koszulEntry y (subsetLabel n j a) T ≫
    koszulEntry y' T (subsetLabel n (j + 1 + 1) c)) fun T hT =>
      koszulEntry_comp_eq_zero y (by rw [subsetLabel_card]; exact hT) _).trans
    (koszulEntry_comp_koszulEntry y y' hcomm _ _)

theorem homotopy_middle_of_entries {P0 P1 P2 X0 X1 X2 : D} (l : Fin (n + 1)) (j : ℕ)
    (i0 : Fin (Nat.choose (n + 1) j) → (X0 ⟶ P0)) (p0 : Fin (Nat.choose (n + 1) j) → (P0 ⟶ X0))
    (i1 : Fin (Nat.choose (n + 1) (j + 1)) → (X1 ⟶ P1))
    (p1 : Fin (Nat.choose (n + 1) (j + 1)) → (P1 ⟶ X1))
    (i2 : Fin (Nat.choose (n + 1) (j + 1 + 1)) → (X2 ⟶ P2))
    (p2 : Fin (Nat.choose (n + 1) (j + 1 + 1)) → (P2 ⟶ X2))
    (h0tot : ∑ a, p0 a ≫ i0 a = 𝟙 P0) (h1tot : ∑ a, p1 a ≫ i1 a = 𝟙 P1)
    (h2tot : ∑ a, p2 a ≫ i2 a = 𝟙 P2)
    (h1ip : ∀ a b, i1 a ≫ p1 b = if a = b then 𝟙 X1 else 0)
    (y : Fin (n + 1) → (X0 ⟶ X1)) (y' : Fin (n + 1) → (X1 ⟶ X2)) (z : X1 ⟶ X0) (z' : X2 ⟶ X1)
    (hzy : z ≫ y l = 𝟙 X1) (hyz : y' l ≫ z' = 𝟙 X1) (hcomm : ∀ a, z ≫ y a = y' a ≫ z')
    (h0 : P1 ⟶ P0) (δ0 : P0 ⟶ P1) (δ1 : P1 ⟶ P2) (h1 : P2 ⟶ P1)
    (hh0 : ∀ a b, i1 a ≫ h0 ≫ p0 b =
      contractionEntry l z (subsetLabel n (j + 1) a) (subsetLabel n j b))
    (hδ0 : ∀ a b, i0 a ≫ δ0 ≫ p1 b = koszulEntry y (subsetLabel n j a) (subsetLabel n (j + 1) b))
    (hδ1 : ∀ a b, i1 a ≫ δ1 ≫ p2 b =
      koszulEntry y' (subsetLabel n (j + 1) a) (subsetLabel n (j + 1 + 1) b))
    (hh1 : ∀ a b, i2 a ≫ h1 ≫ p1 b =
      contractionEntry l z' (subsetLabel n (j + 1 + 1) a) (subsetLabel n (j + 1) b)) :
    h0 ≫ δ0 + δ1 ≫ h1 = 𝟙 P1 := by
  refine eq_of_entries i1 p1 i1 p1 h1tot h1tot fun a c => ?_
  rw [Preadditive.add_comp, Preadditive.comp_add, entry_comp i0 p0 h0tot,
    entry_comp i2 p2 h2tot, Category.id_comp, h1ip]
  simp only [hh0, hδ0, hδ1, hh1]
  have e1 : ∑ b, contractionEntry l z (subsetLabel n (j + 1) a) (subsetLabel n j b) ≫
      koszulEntry y (subsetLabel n j b) (subsetLabel n (j + 1) c) =
      ∑ a', contractA l z y (subsetLabel n (j + 1) a) (subsetLabel n (j + 1) c) a' :=
    (sum_subsetLabel n j (fun S => contractionEntry l z (subsetLabel n (j + 1) a) S ≫
      koszulEntry y S (subsetLabel n (j + 1) c)) fun S hS =>
        contractionEntry_comp_eq_zero l z (by rw [subsetLabel_card]; omega) _).trans
      (sum_contractionEntry_comp_koszulEntry l z y _ _)
  have e2 : ∑ b, koszulEntry y' (subsetLabel n (j + 1) a) (subsetLabel n (j + 1 + 1) b) ≫
      contractionEntry l z' (subsetLabel n (j + 1 + 1) b) (subsetLabel n (j + 1) c) =
      ∑ a', contractB l y' z' (subsetLabel n (j + 1) a) (subsetLabel n (j + 1) c) a' :=
    (sum_subsetLabel n (j + 1 + 1) (fun U => koszulEntry y' (subsetLabel n (j + 1) a) U ≫
      contractionEntry l z' U (subsetLabel n (j + 1) c)) fun U hU =>
        koszulEntry_comp_eq_zero y' (by rw [subsetLabel_card]; exact hU) _).trans
      (sum_koszulEntry_comp_contractionEntry l y' z' _ _)
  rw [e1, e2, ← Finset.sum_add_distrib]
  by_cases hac : a = c
  · subst c
    rw [ite_eq_left rfl, Finset.sum_congr rfl fun a' _ =>
      contractA_add_contractB_self l z y y' z' hzy hyz (subsetLabel n (j + 1) a) a',
      Finset.sum_ite_eq' Finset.univ l, ite_eq_left (Finset.mem_univ l)]
  · rw [ite_eq_right hac]
    exact Finset.sum_eq_zero fun a' _ => contractA_add_contractB_of_ne l z y y' z'
      (fun h => hac (subsetLabel_injective n (j + 1) h)) a' (hcomm a')

theorem homotopy_start_of_entries {P0 P1 X0 X1 : D} (l : Fin (n + 1))
    (i0 : Fin (Nat.choose (n + 1) 0) → (X0 ⟶ P0)) (p0 : Fin (Nat.choose (n + 1) 0) → (P0 ⟶ X0))
    (i1 : Fin (Nat.choose (n + 1) (0 + 1)) → (X1 ⟶ P1))
    (p1 : Fin (Nat.choose (n + 1) (0 + 1)) → (P1 ⟶ X1))
    (h0tot : ∑ a, p0 a ≫ i0 a = 𝟙 P0) (h1tot : ∑ a, p1 a ≫ i1 a = 𝟙 P1)
    (h0ip : ∀ a b, i0 a ≫ p0 b = if a = b then 𝟙 X0 else 0)
    (y : Fin (n + 1) → (X0 ⟶ X1)) (z : X1 ⟶ X0) (hyz : y l ≫ z = 𝟙 X0)
    (δ0 : P0 ⟶ P1) (h0 : P1 ⟶ P0)
    (hδ0 : ∀ a b, i0 a ≫ δ0 ≫ p1 b = koszulEntry y (subsetLabel n 0 a) (subsetLabel n (0 + 1) b))
    (hh0 : ∀ a b, i1 a ≫ h0 ≫ p0 b =
      contractionEntry l z (subsetLabel n (0 + 1) a) (subsetLabel n 0 b)) :
    δ0 ≫ h0 = 𝟙 P0 := by
  refine eq_of_entries i0 p0 i0 p0 h0tot h0tot fun a c => ?_
  rw [entry_comp i1 p1 h1tot, Category.id_comp, h0ip]
  simp only [hδ0, hh0]
  have hempty : ∀ b, subsetLabel n 0 b = ∅ := fun b =>
    Finset.card_eq_zero.mp (subsetLabel_card n 0 b)
  have hac : a = c := subsetLabel_injective n 0 ((hempty a).trans (hempty c).symm)
  subst c
  rw [ite_eq_left rfl]
  exact (sum_subsetLabel n (0 + 1) (fun U => koszulEntry y (subsetLabel n 0 a) U ≫
    contractionEntry l z U (subsetLabel n 0 a)) fun U hU =>
      koszulEntry_comp_eq_zero y (by rw [subsetLabel_card]; exact hU) _).trans
    ((sum_koszulEntry_comp_contractionEntry l y z _ _).trans
      (sum_contractB_self l y z hyz (by rw [hempty a]; exact Finset.notMem_empty l)))

theorem homotopy_end_of_entries {P0 P1 X0 X1 : D} (l : Fin (n + 1))
    (i0 : Fin (Nat.choose (n + 1) n) → (X0 ⟶ P0)) (p0 : Fin (Nat.choose (n + 1) n) → (P0 ⟶ X0))
    (i1 : Fin (Nat.choose (n + 1) (n + 1)) → (X1 ⟶ P1))
    (p1 : Fin (Nat.choose (n + 1) (n + 1)) → (P1 ⟶ X1))
    (h0tot : ∑ a, p0 a ≫ i0 a = 𝟙 P0) (h1tot : ∑ a, p1 a ≫ i1 a = 𝟙 P1)
    (h1ip : ∀ a b, i1 a ≫ p1 b = if a = b then 𝟙 X1 else 0)
    (y : Fin (n + 1) → (X0 ⟶ X1)) (z : X1 ⟶ X0) (hzy : z ≫ y l = 𝟙 X1)
    (h0 : P1 ⟶ P0) (δ0 : P0 ⟶ P1)
    (hh0 : ∀ a b, i1 a ≫ h0 ≫ p0 b =
      contractionEntry l z (subsetLabel n (n + 1) a) (subsetLabel n n b))
    (hδ0 : ∀ a b, i0 a ≫ δ0 ≫ p1 b = koszulEntry y (subsetLabel n n a) (subsetLabel n (n + 1) b)) :
    h0 ≫ δ0 = 𝟙 P1 := by
  refine eq_of_entries i1 p1 i1 p1 h1tot h1tot fun a c => ?_
  rw [entry_comp i0 p0 h0tot, Category.id_comp, h1ip]
  simp only [hh0, hδ0]
  have huniv : ∀ b, subsetLabel n (n + 1) b = Finset.univ := fun b =>
    Finset.eq_univ_of_card _ (by rw [subsetLabel_card, Fintype.card_fin])
  have hac : a = c := subsetLabel_injective n (n + 1) ((huniv a).trans (huniv c).symm)
  subst c
  rw [ite_eq_left rfl]
  exact (sum_subsetLabel n n (fun S => contractionEntry l z (subsetLabel n (n + 1) a) S ≫
    koszulEntry y S (subsetLabel n (n + 1) a)) fun S hS =>
      contractionEntry_comp_eq_zero l z (by rw [subsetLabel_card]; omega) _).trans
    ((sum_contractionEntry_comp_koszulEntry l z y _ _).trans
      (sum_contractA_self l z y hzy (by rw [huniv a]; exact Finset.mem_univ l)))

end Assembly

/-! ## The Koszul complex of commuting maps and its contraction -/

section Koszul

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

theorem biproduct_ι_π_const {J : Type*} [Fintype J] [DecidableEq J] (X : C) (a b : J) :
    biproduct.ι (fun _ : J => X) a ≫ biproduct.π (fun _ : J => X) b =
      if a = b then 𝟙 X else 0 := by
  by_cases h : a = b
  · subst h
    rw [biproduct.ι_π_self, ite_eq_left rfl]
  · rw [biproduct.ι_π_ne _ h, ite_eq_right h]

theorem map_biproduct_ι_π_const {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] {J : Type*} [Fintype J] [DecidableEq J] (X : C) (a b : J) :
    F.map (biproduct.ι (fun _ : J => X) a) ≫ F.map (biproduct.π (fun _ : J => X) b) =
      if a = b then 𝟙 (F.obj X) else 0 := by
  rw [← F.map_comp, biproduct_ι_π_const]
  split_ifs
  · exact F.map_id X
  · exact F.map_zero _ _

theorem map_biproduct_total {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] {J : Type*} [Fintype J] (X : C) :
    ∑ a, F.map (biproduct.π (fun _ : J => X) a) ≫ F.map (biproduct.ι (fun _ : J => X) a) =
      𝟙 (F.obj (⨁ fun _ : J => X)) := by
  simp only [← F.map_comp]
  rw [← F.map_sum, biproduct.total, F.map_id]

omit [HasFiniteBiproducts C] in
theorem map_koszulEntry {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] {n : ℕ} {X Y : C} (y : Fin (n + 1) → (X ⟶ Y)) (S T : Finset (Fin (n + 1))) :
    F.map (koszulEntry y S T) = koszulEntry (fun a => F.map (y a)) S T := by
  unfold koszulEntry
  rw [F.map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · exact F.map_zsmul
  · exact F.map_zero _ _

/-- The Koszul differential `K j ⟶ K (j + 1)` of the commuting maps `x`, with the summands of
`K j` labelled by the `j`-element subsets of `Fin (n + 1)`. -/
def koszulDifferential (n d : ℕ) (O : ℕ → C) (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1))
    (j : ℕ) :
    (⨁ fun _ : Fin (Nat.choose (n + 1) j) => O (d + j)) ⟶
      (⨁ fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1))) :=
  ∑ a, ∑ b, biproduct.π (fun _ : Fin (Nat.choose (n + 1) j) => O (d + j)) a ≫
    koszulEntry (X := O (d + j)) (Y := O (d + (j + 1))) (fun l => x l (d + j))
      (subsetLabel n j a) (subsetLabel n (j + 1) b) ≫
    biproduct.ι (fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1))) b

theorem koszulDifferential_entry (n d : ℕ) (O : ℕ → C)
    (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1)) (j : ℕ) (a : Fin (Nat.choose (n + 1) j))
    (b : Fin (Nat.choose (n + 1) (j + 1))) :
    biproduct.ι (fun _ : Fin (Nat.choose (n + 1) j) => O (d + j)) a ≫
        koszulDifferential n d O x j ≫
        biproduct.π (fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1))) b =
      koszulEntry (X := O (d + j)) (Y := O (d + (j + 1))) (fun l => x l (d + j))
        (subsetLabel n j a) (subsetLabel n (j + 1) b) := by
  unfold koszulDifferential
  exact entry_matrix _ _ _ _ (biproduct_ι_π_const _) (biproduct_ι_π_const _)
    (fun a' b' => koszulEntry (X := O (d + j)) (Y := O (d + (j + 1))) (fun l => x l (d + j))
      (subsetLabel n j a') (subsetLabel n (j + 1) b')) a b

theorem koszulDifferential_comp (n d : ℕ) (O : ℕ → C)
    (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1))
    (hcomm : ∀ l m e, x l e ≫ x m (e + 1) = x m e ≫ x l (e + 1)) (j : ℕ) :
    koszulDifferential n d O x j ≫ koszulDifferential n d O x (j + 1) = 0 :=
  comp_eq_zero_of_entries j
    (biproduct.ι fun _ : Fin (Nat.choose (n + 1) j) => O (d + j))
    (biproduct.π fun _ : Fin (Nat.choose (n + 1) j) => O (d + j))
    (biproduct.ι fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1)))
    (biproduct.π fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1)))
    (biproduct.ι fun _ : Fin (Nat.choose (n + 1) (j + 1 + 1)) => O (d + (j + 1 + 1)))
    (biproduct.π fun _ : Fin (Nat.choose (n + 1) (j + 1 + 1)) => O (d + (j + 1 + 1)))
    biproduct.total biproduct.total biproduct.total
    (fun l => x l (d + j)) (fun l => x l (d + (j + 1))) (fun a b => hcomm a b (d + j)) _ _
    (koszulDifferential_entry n d O x j) (koszulDifferential_entry n d O x (j + 1))

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- The inverse of `F (xₗ e)`. -/
def coordinateInverse (F : C ⥤ D) {n : ℕ} {O : ℕ → C}
    (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1)) (l : Fin (n + 1))
    (hl : ∀ e, IsIso (F.map (x l e))) (e : ℕ) : F.obj (O (e + 1)) ⟶ F.obj (O e) :=
  haveI := hl e
  inv (F.map (x l e))

omit [Preadditive C] [HasFiniteBiproducts C] [Preadditive D] in
theorem coordinateInverse_comp (F : C ⥤ D) {n : ℕ} {O : ℕ → C}
    (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1)) (l : Fin (n + 1))
    (hl : ∀ e, IsIso (F.map (x l e))) (e : ℕ) :
    coordinateInverse F x l hl e ≫ F.map (x l e) = 𝟙 _ := by
  have := hl e
  exact IsIso.inv_hom_id _

omit [Preadditive C] [HasFiniteBiproducts C] [Preadditive D] in
theorem comp_coordinateInverse (F : C ⥤ D) {n : ℕ} {O : ℕ → C}
    (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1)) (l : Fin (n + 1))
    (hl : ∀ e, IsIso (F.map (x l e))) (e : ℕ) :
    F.map (x l e) ≫ coordinateInverse F x l hl e = 𝟙 _ := by
  have := hl e
  exact IsIso.hom_inv_id _

omit [Preadditive C] [HasFiniteBiproducts C] [Preadditive D] in
theorem coordinateInverse_comm (F : C ⥤ D) {n : ℕ} {O : ℕ → C}
    (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1))
    (hcomm : ∀ l m e, x l e ≫ x m (e + 1) = x m e ≫ x l (e + 1)) (l : Fin (n + 1))
    (hl : ∀ e, IsIso (F.map (x l e))) (a : Fin (n + 1)) (e : ℕ) :
    coordinateInverse F x l hl e ≫ F.map (x a e) =
      F.map (x a (e + 1)) ≫ coordinateInverse F x l hl (e + 1) := by
  have := hl e
  have := hl (e + 1)
  exact inv_comp_eq_comp_inv _ _ _ _ (by rw [← F.map_comp, ← F.map_comp, hcomm])

/-- The contraction `F (K (j + 1)) ⟶ F (K j)` in the direction `l` along which `F` makes the
maps invertible. -/
def koszulContraction (F : C ⥤ D) (n d : ℕ) (O : ℕ → C)
    (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1)) (l : Fin (n + 1))
    (hl : ∀ e, IsIso (F.map (x l e))) (j : ℕ) :
    F.obj (⨁ fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1))) ⟶
      F.obj (⨁ fun _ : Fin (Nat.choose (n + 1) j) => O (d + j)) :=
  ∑ a, ∑ b, F.map (biproduct.π (fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1))) a) ≫
    contractionEntry (X := F.obj (O (d + j))) (Y := F.obj (O (d + (j + 1)))) l
      (coordinateInverse F x l hl (d + j)) (subsetLabel n (j + 1) a) (subsetLabel n j b) ≫
    F.map (biproduct.ι (fun _ : Fin (Nat.choose (n + 1) j) => O (d + j)) b)

theorem koszulContraction_entry (F : C ⥤ D) [F.Additive] (n d : ℕ) (O : ℕ → C)
    (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1)) (l : Fin (n + 1))
    (hl : ∀ e, IsIso (F.map (x l e))) (j : ℕ) (a : Fin (Nat.choose (n + 1) (j + 1)))
    (b : Fin (Nat.choose (n + 1) j)) :
    F.map (biproduct.ι (fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1))) a) ≫
        koszulContraction F n d O x l hl j ≫
        F.map (biproduct.π (fun _ : Fin (Nat.choose (n + 1) j) => O (d + j)) b) =
      contractionEntry (X := F.obj (O (d + j))) (Y := F.obj (O (d + (j + 1)))) l
        (coordinateInverse F x l hl (d + j)) (subsetLabel n (j + 1) a) (subsetLabel n j b) := by
  unfold koszulContraction
  exact entry_matrix _ _ _ _ (map_biproduct_ι_π_const F _) (map_biproduct_ι_π_const F _)
    (fun a' b' => contractionEntry (X := F.obj (O (d + j))) (Y := F.obj (O (d + (j + 1)))) l
      (coordinateInverse F x l hl (d + j)) (subsetLabel n (j + 1) a') (subsetLabel n j b')) a b

theorem map_koszulDifferential_entry (F : C ⥤ D) [F.Additive] (n d : ℕ) (O : ℕ → C)
    (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1)) (j : ℕ) (a : Fin (Nat.choose (n + 1) j))
    (b : Fin (Nat.choose (n + 1) (j + 1))) :
    F.map (biproduct.ι (fun _ : Fin (Nat.choose (n + 1) j) => O (d + j)) a) ≫
        F.map (koszulDifferential n d O x j) ≫
        F.map (biproduct.π (fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1))) b) =
      koszulEntry (X := F.obj (O (d + j))) (Y := F.obj (O (d + (j + 1))))
        (fun m => F.map (x m (d + j))) (subsetLabel n j a) (subsetLabel n (j + 1) b) := by
  rw [← F.map_comp, ← F.map_comp, koszulDifferential_entry, map_koszulEntry]

theorem koszulContraction_start (F : C ⥤ D) [F.Additive] (n d : ℕ) (O : ℕ → C)
    (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1)) (l : Fin (n + 1))
    (hl : ∀ e, IsIso (F.map (x l e))) :
    F.map (koszulDifferential n d O x 0) ≫ koszulContraction F n d O x l hl 0 = 𝟙 _ :=
  homotopy_start_of_entries l
    (fun a => F.map (biproduct.ι (fun _ : Fin (Nat.choose (n + 1) 0) => O (d + 0)) a))
    (fun a => F.map (biproduct.π (fun _ : Fin (Nat.choose (n + 1) 0) => O (d + 0)) a))
    (fun a => F.map (biproduct.ι (fun _ : Fin (Nat.choose (n + 1) (0 + 1)) => O (d + (0 + 1))) a))
    (fun a => F.map (biproduct.π (fun _ : Fin (Nat.choose (n + 1) (0 + 1)) => O (d + (0 + 1))) a))
    (map_biproduct_total F _) (map_biproduct_total F _)
    (map_biproduct_ι_π_const F _) (fun m => F.map (x m (d + 0)))
    (coordinateInverse F x l hl (d + 0)) (comp_coordinateInverse F x l hl (d + 0)) _ _
    (map_koszulDifferential_entry F n d O x 0) (koszulContraction_entry F n d O x l hl 0)

theorem koszulContraction_middle (F : C ⥤ D) [F.Additive] (n d : ℕ) (O : ℕ → C)
    (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1))
    (hcomm : ∀ l m e, x l e ≫ x m (e + 1) = x m e ≫ x l (e + 1)) (l : Fin (n + 1))
    (hl : ∀ e, IsIso (F.map (x l e))) (j : ℕ) :
    koszulContraction F n d O x l hl j ≫ F.map (koszulDifferential n d O x j) +
        F.map (koszulDifferential n d O x (j + 1)) ≫ koszulContraction F n d O x l hl (j + 1) =
      𝟙 _ :=
  homotopy_middle_of_entries l j
    (fun a => F.map (biproduct.ι (fun _ : Fin (Nat.choose (n + 1) j) => O (d + j)) a))
    (fun a => F.map (biproduct.π (fun _ : Fin (Nat.choose (n + 1) j) => O (d + j)) a))
    (fun a => F.map (biproduct.ι (fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1))) a))
    (fun a => F.map (biproduct.π (fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1))) a))
    (fun a => F.map (biproduct.ι
      (fun _ : Fin (Nat.choose (n + 1) (j + 1 + 1)) => O (d + (j + 1 + 1))) a))
    (fun a => F.map (biproduct.π
      (fun _ : Fin (Nat.choose (n + 1) (j + 1 + 1)) => O (d + (j + 1 + 1))) a))
    (map_biproduct_total F _) (map_biproduct_total F _)
    (map_biproduct_total F _) (map_biproduct_ι_π_const F _) (fun m => F.map (x m (d + j)))
    (fun m => F.map (x m (d + (j + 1)))) (coordinateInverse F x l hl (d + j))
    (coordinateInverse F x l hl (d + (j + 1))) (coordinateInverse_comp F x l hl (d + j))
    (comp_coordinateInverse F x l hl (d + (j + 1)))
    (fun a => coordinateInverse_comm F x hcomm l hl a (d + j)) _ _ _ _
    (koszulContraction_entry F n d O x l hl j) (map_koszulDifferential_entry F n d O x j)
    (map_koszulDifferential_entry F n d O x (j + 1))
    (koszulContraction_entry F n d O x l hl (j + 1))

theorem koszulContraction_end (F : C ⥤ D) [F.Additive] (n d : ℕ) (O : ℕ → C)
    (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1)) (l : Fin (n + 1))
    (hl : ∀ e, IsIso (F.map (x l e))) :
    koszulContraction F n d O x l hl n ≫ F.map (koszulDifferential n d O x n) = 𝟙 _ :=
  homotopy_end_of_entries l
    (fun a => F.map (biproduct.ι (fun _ : Fin (Nat.choose (n + 1) n) => O (d + n)) a))
    (fun a => F.map (biproduct.π (fun _ : Fin (Nat.choose (n + 1) n) => O (d + n)) a))
    (fun a => F.map (biproduct.ι (fun _ : Fin (Nat.choose (n + 1) (n + 1)) => O (d + (n + 1))) a))
    (fun a => F.map (biproduct.π (fun _ : Fin (Nat.choose (n + 1) (n + 1)) => O (d + (n + 1))) a))
    (map_biproduct_total F _) (map_biproduct_total F _)
    (map_biproduct_ι_π_const F _) (fun m => F.map (x m (d + n)))
    (coordinateInverse F x l hl (d + n)) (coordinateInverse_comp F x l hl (d + n)) _ _
    (koszulContraction_entry F n d O x l hl n) (map_koszulDifferential_entry F n d O x n)

end Koszul

/-- The Koszul complex of commuting maps `xₗ e : O e ⟶ O (e + 1)` in a preadditive category with
finite biproducts is a complex that every additive functor making one `xₗ` invertible contracts.
Source: Stacks Project (2026), §15.28 (Koszul complexes; a Koszul complex on a sequence one of whose
terms is a unit is homotopic to zero), citation not checked against the text; differential
`koszulDifferential`, contraction `koszulContraction`. -/
theorem koszulComplexContractible_holds : KoszulComplexContractible.{u} := by
  intro C _ _ _ n d O x hcomm
  refine ⟨koszulDifferential n d O x, koszulDifferential_comp n d O x hcomm, ?_⟩
  intro D _ _ F _ l hl
  exact ⟨koszulContraction F n d O x l hl, koszulContraction_start F n d O x l hl,
    fun j _ => koszulContraction_middle F n d O x hcomm l hl j,
    koszulContraction_end F n d O x l hl⟩

#print axioms koszulComplexContractible_holds

end HodgeLean.Foundations.Library.BaseChange.KoszulComplexContraction
