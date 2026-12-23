module

public import HodgeLean.Foundations.Program.PrymParabolicSimplicesGeom

@[expose] public section

/-! # Explicit sphere triangles at an arbitrary puncture count -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- Equally spaced arc crossing points, with the two outer ones symmetric about the center. -/
def peripheralStandardWaist (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  -11 / 2 + (i.val : ℝ) - ((n : ℝ) + 1) / 2

/-- The finite punctures lie halfway between adjacent arc crossing points. -/
def peripheralStandardMark (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  -11 / 2 + (i.val : ℝ) - (n : ℝ) / 2

/-- A sphere cone with an arbitrary nonzero signed width, using the existing infinity chart.
Source: `hg5_coneFun_continuous`; radial cones through infinity in G32 Figure 1. -/
def peripheralStandardCone (k : ℝ) (hk : k ≠ 0) : C(StdSimplex ℝ (Fin 3), OnePoint ℂ) :=
  hg5_chartInv.comp ⟨hg5_coneFun k, hg5_coneFun_continuous k hk⟩

/-- The two triangles of each sector, for `n + 1` finite punctures and infinity.
Source: the explicit wedge and cone maps `hg5_wedge`, `hg5_coneFun` in G32 Figure 1. -/
def peripheralStandardTriangle (n : ℕ) :
    hg2_Tri Unit (n + 2) → C(StdSimplex ℝ (Fin 3), OnePoint ℂ)
  | Sum.inl (i, _) =>
    if h : i.val < n + 1 then
      (⟨((↑) : ℂ → OnePoint ℂ), OnePoint.continuous_coe⟩ : C(ℂ, OnePoint ℂ)).comp
        (hg5_wedge (peripheralStandardWaist n i) (peripheralStandardMark n ⟨i.val, h⟩))
    else peripheralStandardCone ((n : ℝ) + 1) (by positivity)
  | Sum.inr (i, _) =>
    if h : i.val < n + 1 then
      (⟨((↑) : ℂ → OnePoint ℂ), OnePoint.continuous_coe⟩ : C(ℂ, OnePoint ℂ)).comp
        (hg5_wedge (peripheralStandardWaist n (finRotate (n + 2) i))
          (peripheralStandardMark n ⟨i.val, h⟩))
    else peripheralStandardCone (-((n : ℝ) + 1)) (neg_ne_zero.mpr (by positivity))

/-- Every standard triangle is embedded, at every puncture count at least two. -/
theorem peripheral_standard_triangle_injective (n : ℕ) (τ : hg2_Tri Unit (n + 2)) :
    Function.Injective (peripheralStandardTriangle n τ) := by
  rcases τ with ⟨i, _⟩ | ⟨i, _⟩
  · by_cases hi : i.val < n + 1
    · have huv : peripheralStandardWaist n i ≠ peripheralStandardMark n ⟨i.val, hi⟩ := by
        dsimp [peripheralStandardWaist, peripheralStandardMark]
        linarith
      intro a b hab
      simp only [peripheralStandardTriangle, dif_pos hi, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk] at hab
      exact hg5_wedge_injective _ _ huv (OnePoint.coe_injective hab)
    · simp only [peripheralStandardTriangle, dif_neg hi]
      exact hg5_chartInv_injective.comp
        (hg5_coneFun_injective ((n : ℝ) + 1) (by positivity))
  · by_cases hi : i.val < n + 1
    · have hrot : (finRotate (n + 2) i).val = i.val + 1 := by
        rw [hg_finRotate_val]
        split_ifs <;> omega
      have huv : peripheralStandardWaist n (finRotate (n + 2) i) ≠
          peripheralStandardMark n ⟨i.val, hi⟩ := by
        dsimp [peripheralStandardWaist, peripheralStandardMark]
        rw [hrot, Nat.cast_add, Nat.cast_one]
        linarith
      intro a b hab
      simp only [peripheralStandardTriangle, dif_pos hi, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk] at hab
      exact hg5_wedge_injective _ _ huv (OnePoint.coe_injective hab)
    · simp only [peripheralStandardTriangle, dif_neg hi]
      exact hg5_chartInv_injective.comp
        (hg5_coneFun_injective (-((n : ℝ) + 1))
          (neg_ne_zero.mpr (by positivity)))

#print axioms peripheralStandardCone
#print axioms peripheralStandardTriangle
#print axioms peripheral_standard_triangle_injective

end HodgeLean.Foundations.Program.G34Native
