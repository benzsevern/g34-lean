module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions
public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeBasis
public import Mathlib.Algebra.Group.End
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Interval actions on a three-generator sphere presentation -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every interval action for a three-generator sphere presentation is inner. -/
theorem peripheral_three_interval_inner {A : Type} [Group A]
    (δ : Fin 3 → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin 3 → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (s : PeripheralIntervalAction δ) : ∃ g : A, ∀ x, s.hom x = g * x * g⁻¹ := by
  let g := if s.left = s.right then 1 else
    if s.negative then (peripheralIntervalProduct δ s.left s.right)⁻¹
    else peripheralIntervalProduct δ s.left s.right
  refine ⟨g, ?_⟩
  have hlast : δ 2 = (δ 1 * δ 0)⁻¹ := by
    simpa [List.ofFn_succ] using peripheral_last_eq δ hp
  have heq : s.hom = (MulAut.conj g).toMonoidHom := by
    apply peripheral_presentation_hom_ext δ hp hu
    intro j
    rw [s.on_generator]
    change (if s.left ≤ j ∧ j ≤ s.right then
      (if s.negative then (peripheralIntervalProduct δ s.left s.right)⁻¹
        else peripheralIntervalProduct δ s.left s.right) * δ j *
      (if s.negative then (peripheralIntervalProduct δ s.left s.right)⁻¹
        else peripheralIntervalProduct δ s.left s.right)⁻¹ else δ j) = g * δ j * g⁻¹
    dsimp only [g]
    have hord := s.ordered
    generalize ha : s.left = a at hord ⊢
    generalize hb : s.right = b at hord ⊢
    fin_cases a <;> fin_cases b <;> try omega
    all_goals fin_cases j
    all_goals cases hn : s.negative
    all_goals simp [peripheralIntervalProduct, List.finRange, List.ofFn_succ, hn, hlast]
    all_goals group
  intro x
  exact DFunLike.congr_fun heq x

end HodgeLean.Foundations.Program.G34Native
