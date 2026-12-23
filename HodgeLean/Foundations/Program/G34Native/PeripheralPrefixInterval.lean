module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeBasis
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.Group.End
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The interval omitting the final puncture -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The prefix interval retains the reversed product of all but the final generator. -/
theorem peripheral_prefix_interval_product {A : Type} [Group A] {n : ℕ}
    (δ : Fin (n + 2) → A) :
    peripheralIntervalProduct δ 0 (Fin.last n).castSucc =
      (List.ofFn (fun j : Fin (n + 1) => δ j.castSucc)).reverse.prod := by
  unfold peripheralIntervalProduct
  have hf : (List.finRange (n + 2)).filter
      (fun j => decide ((0 : Fin (n + 2)) ≤ j ∧ j ≤ (Fin.last n).castSucc)) =
      (List.finRange (n + 1)).map Fin.castSucc := by
    rw [List.finRange_succ_last, List.filter_append, List.filter_map]
    simp [Function.comp_def, Fin.castSucc_le_castSucc_iff, Fin.le_last]
  rw [hf]
  simp only [List.ofFn_eq_map, List.map_reverse, List.map_map, Function.comp_def]

/-- A prefix containing all but the final puncture acts by one common conjugation. -/
theorem peripheral_prefix_interval_inner {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (s : PeripheralIntervalAction δ)
    (hl : s.left.val = 0) (hr : s.right.val + 2 = r) :
    ∃ g : A, ∀ x, s.hom x = g * x * g⁻¹ := by
  cases r with
  | zero => exact Fin.elim0 s.left
  | succ m =>
      cases m with
      | zero => omega
      | succ n =>
          have hleft : s.left = 0 := Fin.ext hl
          have hright : s.right = (Fin.last n).castSucc := Fin.ext (by simp; omega)
          let B := peripheralIntervalProduct δ s.left s.right
          let c := if s.negative then B⁻¹ else B
          have hB : B = (δ (Fin.last (n + 1)))⁻¹ := by
            dsimp only [B]
            rw [hleft, hright, peripheral_prefix_interval_product,
              peripheral_last_eq δ hp, inv_inv]
          have heq : s.hom = (MulAut.conj c).toMonoidHom := by
            apply peripheral_presentation_hom_ext δ hp hu
            intro j
            rw [s.on_generator]
            change (if s.left ≤ j ∧ j ≤ s.right then c * δ j * c⁻¹ else δ j) =
              c * δ j * c⁻¹
            induction j using Fin.lastCases with
            | cast j =>
                rw [ite_eq_left (by rw [hleft, hright]; exact ⟨Fin.zero_le _, Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)⟩)]
            | last =>
                rw [ite_eq_right (by simp [hright])]
                dsimp only [c]
                rw [hB]
                split <;> group
          exact ⟨c, fun x => DFunLike.congr_fun heq x⟩

end HodgeLean.Foundations.Program.G34Native
