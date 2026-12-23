module

public import HodgeLean.Foundations.Program.G34Native.PeripheralComplementaryIntervals
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalConstruction
public import HodgeLean.Foundations.Program.G34Native.PeripheralSingletonInterval
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedHomeomorph

@[expose] public section

/-! # Reducing positive sphere interval realization to finite endpoint blocks -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Realization of finite endpoint blocks suffices for all positive intervals,
with one explicit common conjugator for intervals through the final puncture. -/
theorem peripheral_positive_interval_realization_of_finite {n : ℕ}
    (b : Fin (n + 1) → OnePoint ℂ)
    (y : {z : OnePoint ℂ // z ∉ Set.range b})
    (δ : Fin (n + 1) → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin (n + 1) → H),
      (List.ofFn v).reverse.prod = 1 → ∃! φ :
        FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →* H, ∀ j, φ (δ j) = v j)
    (hf : ∀ t : PeripheralIntervalAction δ, t.negative = false → t.right < Fin.last n →
      ∃ (E : PeripheralBasedHomeomorph b y)
        (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y),
        ∀ x, t.hom x = g * E.induced x * g⁻¹)
    (s : PeripheralIntervalAction δ) (hs : s.negative = false) :
    ∃ (E : PeripheralBasedHomeomorph b y)
      (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y),
      ∀ x, s.hom x = g * E.induced x * g⁻¹ := by
  by_cases hr : s.right < Fin.last n
  · exact hf s hs hr
  have hright : s.right = Fin.last n := le_antisymm (Fin.le_last _) (le_of_not_gt hr)
  by_cases hl : s.left = 0
  · have hB : peripheralIntervalProduct δ s.left s.right = 1 := by
      unfold peripheralIntervalProduct
      rw [hl, hright]
      simp only [Fin.zero_le, true_and, Fin.le_last, decide_true, List.filter_true]
      simpa only [List.ofFn_eq_map, List.map_reverse] using hp
    refine ⟨PeripheralBasedHomeomorph.refl b y, 1, ?_⟩
    intro x
    rw [peripheral_unit_boundary_interval_hom δ hp hu s hB,
      PeripheralBasedHomeomorph.refl_induced]
    simp only [MonoidHom.id_apply, one_mul, inv_one, mul_one]
  · have hpos : 0 < s.left.val := by
      have hne : s.left.val ≠ 0 := fun h => hl (Fin.ext h)
      omega
    let d : Fin (n + 1) := ⟨s.left.val - 1, by omega⟩
    have had : s.left.val = d.val + 1 := by dsimp [d]; omega
    have hd : d < Fin.last n := by change s.left.val - 1 < n; have := s.left.isLt; omega
    obtain ⟨t, htl, htr, htn⟩ := peripheral_interval_action_exists δ hp hu 0 d (Fin.zero_le _) false
    obtain ⟨E, g, hg⟩ := hf t htn (by rw [htr]; exact hd)
    let B := peripheralIntervalProduct δ s.left (Fin.last n)
    have hcomp (x) : s.hom x = B * t.hom x * B⁻¹ := by
      simpa only [hs, Bool.false_eq_true, ite_false] using
        peripheral_complementary_interval_actions δ hp hu s.left d had s t
          rfl hright htl htr (hs.trans htn.symm) x
    refine ⟨E, B * g, ?_⟩
    intro x
    rw [hcomp, hg]
    group

end HodgeLean.Foundations.Program.G34Native
