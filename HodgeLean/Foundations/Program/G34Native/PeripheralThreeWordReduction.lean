module

public import HodgeLean.Foundations.Program.G34Native.PeripheralThreeTransitions

@[expose] public section

/-! # Pure factors of finite signed three-strand words -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A signed word differs from its actual permutation section by an element of
the subgroup containing the local pure transition factors. -/
theorem peripheral_three_word_residual {G : Type*} [Group G]
    (H : Subgroup G) (a b : G) (h : a * b * a = b * a * b)
    (ha : a * a ∈ H) (hb : b * b ∈ H)
    (hc : ∀ x ∈ H, a * x * a⁻¹ ∈ H ∧ b * x * b⁻¹ ∈ H)
    (w : List (Bool × Bool)) :
    peripheralThreeWordValue a b w * ((peripheralThreeWordState w).value a b)⁻¹ ∈ H := by
  induction w with
  | nil => simpa only [peripheralThreeWordValue, peripheralThreeWordState,
      PeripheralThreeState.value, inv_one, mul_one] using H.one_mem
  | cons p w ih =>
      let q := peripheralThreeWordState w
      let g := if p.2 then (if p.1 then b else a)⁻¹ else (if p.1 then b else a)
      change g * peripheralThreeWordValue a b w * ((q.step p.1).value a b)⁻¹ ∈ H
      have heq : g * peripheralThreeWordValue a b w * ((q.step p.1).value a b)⁻¹ =
          (g * (peripheralThreeWordValue a b w * (q.value a b)⁻¹) * g⁻¹) *
            (g * q.value a b * ((q.step p.1).value a b)⁻¹) := by group
      rw [heq]
      exact H.mul_mem
        (peripheral_three_signed_conjugation H a b ha hb hc p.1 p.2 _ ih)
        (peripheral_three_signed_transition H a b h ha hb hc p.1 p.2 q)

/-- A signed local word with identity permutation belongs to the subgroup generated
by the two adjacent squares and the full twist.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3. -/
theorem peripheral_three_pure_word_closure {G : Type*} [Group G]
    (a b : G) (h : a * b * a = b * a * b) (w : List (Bool × Bool))
    (hp : (peripheralThreeWordState w).permutation = 1) :
    peripheralThreeWordValue a b w ∈
      Subgroup.closure ({a * a, b * b, a * b * a * b * a * b} : Set G) := by
  let H := Subgroup.closure ({a * a, b * b, a * b * a * b * a * b} : Set G)
  have ha : a * a ∈ H := Subgroup.subset_closure (by simp)
  have hb : b * b ∈ H := Subgroup.subset_closure (by simp)
  have hc : ∀ x ∈ H, a * x * a⁻¹ ∈ H ∧ b * x * b⁻¹ ∈ H :=
    peripheral_three_pure_closure_conjugation a b h
  have hr := peripheral_three_word_residual H a b h ha hb hc w
  have hs : peripheralThreeWordState w = PeripheralThreeState.identity :=
    peripheral_three_state_permutation_injective hp
  simpa only [hs, PeripheralThreeState.value, inv_one, mul_one] using hr

end HodgeLean.Foundations.Program.G34Native
