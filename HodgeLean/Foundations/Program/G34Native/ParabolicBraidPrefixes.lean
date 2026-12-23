module

public import HodgeLean.Foundations.Program.G34Native.ParabolicBraidLocalCup

@[expose] public section

/-! # Prefix products under an adjacent Hurwitz move -/
noncomputable section
open Matrix HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Program.G34Native
variable {G K ι : Type*} [Group G] [Field K] [Fintype ι] [DecidableEq ι] {r : ℕ}

lemma braid_entry_other (g : Fin r → G) (a b i : Fin r) (hia : i ≠ a) (hib : i ≠ b) :
    b4_braid a b g i = g i := by
  simp [b4_braid, Function.update, hia, hib, Equiv.swap_apply_of_ne_of_ne]

lemma braid_entry_right (g : Fin r → G) (a b : Fin r) (hab : a ≠ b) :
    b4_braid a b g b = g a := by
  simp [b4_braid, Ne.symm hab]

/-- Every prefix except the one between the two moved entries is retained.
Source: the Hurwitz identity `(xyx⁻¹)x = xy` in a group. -/
theorem braid_prefix_product (g : Fin r → G) (a b : Fin r)
    (hab : b.val = a.val + 1) (k : ℕ) (hk : k ≤ r) :
    ((List.ofFn (b4_braid a b g)).take k).prod =
      if k = b.val then ((List.ofFn g).take a.val).prod * (g a * g b * (g a)⁻¹)
      else ((List.ofFn g).take k).prod := by
  have hne : a ≠ b := by intro h; subst b; omega
  induction k with
  | zero => simp [show (0 : ℕ) ≠ b.val by omega]
  | succ k ih =>
    have hkr : k < r := by omega
    rw [List.prod_take_succ _ k (by simpa using hkr),
      List.prod_take_succ _ k (by simpa using hkr), ih (by omega)]
    simp only [List.getElem_ofFn]
    by_cases ha : k = a.val
    · subst k
      rw [if_neg (by omega), if_pos (by omega)]
      simp only [show (⟨a.val, hkr⟩ : Fin r) = a from Fin.ext rfl, b4_braid,
        Function.update_self]
    · by_cases hb : k = b.val
      · subst k
        rw [if_pos rfl, if_neg (by omega), braid_entry_right g a b hne]
        simp only [show (⟨b.val, hkr⟩ : Fin r) = b from Fin.ext rfl]
        rw [show b.val = a.val + 1 from hab,
          List.prod_take_succ _ a.val (by simpa using a.isLt)]
        simp only [List.getElem_ofFn]
        simp only [show (⟨a.val, a.isLt⟩ : Fin r) = a from Fin.ext rfl]
        group
      · rw [if_neg hb, if_neg (by omega), braid_entry_other g a b ⟨k, hkr⟩
          (by intro h; exact ha (congrArg Fin.val h))
          (by intro h; exact hb (congrArg Fin.val h))]

/-- The corresponding matrix prefix has a single exceptional position.
Source: `braid_prefix_product` and functoriality of a representation. -/
theorem braid_matrix_prefix (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) (k : ℕ) (hk : k ≤ r) :
    ((List.ofFn (pc_tuple σ (b4_braid a b g))).take k).prod =
      if k = b.val then ((List.ofFn (pc_tuple σ g)).take a.val).prod *
        σ (g a * g b * (g a)⁻¹)
      else ((List.ofFn (pc_tuple σ g)).take k).prod := by
  have h := congrArg σ (braid_prefix_product g a b hab k hk)
  change ((List.ofFn (fun i => σ (b4_braid a b g i))).take k).prod =
    if k = b.val then ((List.ofFn (fun i => σ (g i))).take a.val).prod *
      σ (g a * g b * (g a)⁻¹) else ((List.ofFn (fun i => σ (g i))).take k).prod
  simpa only [apply_ite, map_mul, map_list_prod, List.map_take, List.map_ofFn, pc_tuple_unfold, Function.comp_def] using h

#print axioms braid_prefix_product
#print axioms braid_matrix_prefix
end HodgeLean.Foundations.Program.G34Native
