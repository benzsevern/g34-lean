module

public import HodgeLean.Foundations.Program.G34Native.PeripheralWedgeBoundary
public import HodgeLean.Foundations.Program.G34Native.PeripheralConeBoundary
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardProfileOrder

@[expose] public section

/-! # Coordinate lines containing every standard triangle boundary -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Every standard triangle boundary lies on the exterior axis or a named edge profile. -/
theorem peripheral_standard_boundary_lines (n : ℕ) (τ : hg2_Tri Unit (n + 2))
    (a : StdSimplex ℝ (Fin 3)) (ha : ∃ j, a.weights j = 0) :
    peripheralStandardTriangle n τ a = OnePoint.infty ∨
      ∃ w : ℂ, peripheralStandardTriangle n τ a = (w : OnePoint ℂ) ∧
        ((w.re + 11 / 2 = 0 ∧ 10 ≤ |w.im|) ∨
          (|w.im| < 10 ∧
            ((∃ j : Fin (n + 1), hg5_rho w = peripheralStandardMark n j) ∨
              ∃ j : Fin (n + 2), hg5_rho w = peripheralStandardWaist n j))) := by
  rcases τ with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩
  · by_cases hi : i.val < n + 1
    · right
      refine ⟨hg5_wedge (peripheralStandardWaist n i)
        (peripheralStandardMark n ⟨i.val, hi⟩) a, ?_, ?_⟩
      · simp only [peripheralStandardTriangle, dif_pos hi, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk]
      · rcases peripheral_wedge_boundary_lines (peripheralStandardWaist n i)
          (peripheralStandardMark n ⟨i.val, hi⟩) a ha with h | ⟨hy, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨hy, Or.inr ⟨i, h⟩⟩
        · exact Or.inr ⟨hy, Or.inl ⟨⟨i.val, hi⟩, h⟩⟩
    · simp only [peripheralStandardTriangle, dif_neg hi]
      rcases peripheral_cone_boundary_lines ((n : ℝ) + 1) (by positivity) a ha with
        h | ⟨w, hw, h⟩
      · exact Or.inl h
      · right
        refine ⟨w, hw, ?_⟩
        rcases h with h | ⟨hy, hr⟩
        · exact Or.inl h
        · refine Or.inr ⟨hy, Or.inr ⟨⟨n + 1, by omega⟩, ?_⟩⟩
          rw [hr]
          dsimp [peripheralStandardWaist]
          push_cast
          ring
  · by_cases hi : i.val < n + 1
    · right
      refine ⟨hg5_wedge (peripheralStandardWaist n (finRotate (n + 2) i))
        (peripheralStandardMark n ⟨i.val, hi⟩) a, ?_, ?_⟩
      · simp only [peripheralStandardTriangle, dif_pos hi, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk]
      · rcases peripheral_wedge_boundary_lines
          (peripheralStandardWaist n (finRotate (n + 2) i))
          (peripheralStandardMark n ⟨i.val, hi⟩) a ha with h | ⟨hy, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨hy, Or.inr ⟨finRotate (n + 2) i, h⟩⟩
        · exact Or.inr ⟨hy, Or.inl ⟨⟨i.val, hi⟩, h⟩⟩
    · simp only [peripheralStandardTriangle, dif_neg hi]
      rcases peripheral_cone_boundary_lines (-((n : ℝ) + 1))
          (neg_ne_zero.mpr (by positivity)) a ha with h | ⟨w, hw, h⟩
      · exact Or.inl h
      · right
        refine ⟨w, hw, ?_⟩
        rcases h with h | ⟨hy, hr⟩
        · exact Or.inl h
        · refine Or.inr ⟨hy, Or.inr ⟨⟨0, by omega⟩, ?_⟩⟩
          rw [hr]
          dsimp [peripheralStandardWaist]
          norm_num
          <;> ring

#print axioms peripheral_standard_boundary_lines
end HodgeLean.Foundations.Program.G34Native
