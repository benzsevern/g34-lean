module

public import HodgeLean.Foundations.Program.G34Native.PeripheralOrderedSplit
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! # The retained two boundary words of complementary endpoint intervals -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The reversed suffix boundary followed by its complementary prefix is the
whole sphere relation, retaining the order of the two blocks. -/
theorem peripheral_complementary_interval_product {A : Type} [Group A] {n : ℕ}
    (δ : Fin (n + 1) → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (a d : Fin (n + 1)) (had : a.val = d.val + 1) :
    peripheralIntervalProduct δ a (Fin.last n) * peripheralIntervalProduct δ 0 d = 1 := by
  have heq (j : Fin (n + 1)) : (¬j ≤ d) ↔ a ≤ j := by
    change (¬j.val ≤ d.val) ↔ a.val ≤ j.val
    omega
  have hsplit := peripheral_ordered_filter_split (List.finRange (n + 1))
    (List.pairwise_le_finRange _) (fun j => j ≤ d) (fun _ _ hxy hy => le_trans hxy hy)
  simp only [heq] at hsplit
  have hfull : ((List.finRange (n + 1)).reverse.map δ).prod = 1 := by
    simpa only [List.ofFn_eq_map, List.map_reverse] using hp
  rw [← hsplit, List.reverse_append, List.map_append, List.prod_append] at hfull
  simpa only [peripheralIntervalProduct, Fin.zero_le, true_and, Fin.le_last, and_true] using hfull

/-- Same-sign actions on complementary intervals differ by one retained common
inner conjugation, with the sphere relation fixing its exact boundary word. -/
theorem peripheral_complementary_interval_actions {A : Type} [Group A] {n : ℕ}
    (δ : Fin (n + 1) → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin (n + 1) → H),
      (List.ofFn v).reverse.prod = 1 → ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (a d : Fin (n + 1)) (had : a.val = d.val + 1)
    (s t : PeripheralIntervalAction δ)
    (hsl : s.left = a) (hsr : s.right = Fin.last n)
    (htl : t.left = 0) (htr : t.right = d) (hn : s.negative = t.negative) :
    ∀ x, s.hom x =
      (if s.negative then (peripheralIntervalProduct δ a (Fin.last n))⁻¹
        else peripheralIntervalProduct δ a (Fin.last n)) * t.hom x *
      (if s.negative then (peripheralIntervalProduct δ a (Fin.last n))⁻¹
        else peripheralIntervalProduct δ a (Fin.last n))⁻¹ := by
  let B := peripheralIntervalProduct δ a (Fin.last n)
  let c := if s.negative then B⁻¹ else B
  have hprod : B * peripheralIntervalProduct δ 0 d = 1 :=
    peripheral_complementary_interval_product δ hp a d had
  have hC : peripheralIntervalProduct δ 0 d = B⁻¹ := by
    calc
      _ = B⁻¹ * (B * peripheralIntervalProduct δ 0 d) := by group
      _ = _ := by rw [hprod]; group
  have heq : s.hom = (MulAut.conj c).toMonoidHom.comp t.hom := by
    apply peripheral_presentation_hom_ext δ hp hu
    intro j
    change s.hom (δ j) = c * t.hom (δ j) * c⁻¹
    by_cases hj : a ≤ j
    · have hs : s.left ≤ j ∧ j ≤ s.right := by rw [hsl, hsr]; exact ⟨hj, Fin.le_last _⟩
      have ht : ¬ (t.left ≤ j ∧ j ≤ t.right) := by
        rw [htl, htr]
        change ¬ (0 ≤ j.val ∧ j.val ≤ d.val)
        have hj' : a.val ≤ j.val := hj
        omega
      rw [s.on_generator, ite_eq_left hs, t.outside j ht, hsl, hsr]
    · have hs : ¬ (s.left ≤ j ∧ j ≤ s.right) := by rw [hsl, hsr]; exact fun h => hj h.1
      have ht : t.left ≤ j ∧ j ≤ t.right := by
        rw [htl, htr]
        constructor
        · exact Fin.zero_le _
        · change j.val ≤ d.val
          have hj' : ¬ a.val ≤ j.val := hj
          omega
      rw [s.outside j hs, t.on_generator, ite_eq_left ht, htl, htr, hC, ← hn]
      dsimp only [c]
      cases s.negative <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> group
  intro x
  exact DFunLike.congr_fun heq x

end HodgeLean.Foundations.Program.G34Native
