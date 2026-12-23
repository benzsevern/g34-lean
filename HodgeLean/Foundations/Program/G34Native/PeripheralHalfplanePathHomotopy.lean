module

public import HodgeLean.Foundations.Program.G34Native.PeripheralDiskPaths
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Replacing upper detours without moving their regular endpoints -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A path in a weak half-plane is homotopic to a path strictly in that
half-plane in its interior. Real-axis portions of the first path are retained
at the initial homotopy parameter and need not avoid the real axis. -/
theorem peripheral_halfplane_paths_homotopic (A : Set ℂ)
    (hA : ∀ z ∈ A, z.im = 0) {x y : {z : ℂ // z ∉ A}}
    (γ δ : Path x y) (ε : ℝ)
    (hγ : ∀ t : unitInterval, 0 ≤ ε * (γ t : ℂ).im)
    (hδ : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < ε * (δ t : ℂ).im) :
    γ.Homotopic δ := by
  have hsum (u : unitInterval) (z : ℂ) :
      (((1 - (u : ℝ) : ℝ) : ℂ) * z + ((u : ℝ) : ℂ) * z) = z := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hav (p : unitInterval × unitInterval) :
      (((1 - (p.1 : ℝ) : ℝ) : ℂ) * (γ p.2 : ℂ) +
        ((p.1 : ℝ) : ℂ) * (δ p.2 : ℂ)) ∉ A := by
    by_cases ht0 : p.2 = 0
    · rw [ht0, γ.source, δ.source]
      rw [hsum]
      exact x.2
    by_cases ht1 : p.2 = 1
    · rw [ht1, γ.target, δ.target]
      rw [hsum]
      exact y.2
    by_cases hu : p.1 = 0
    · simp only [hu, (show ((0 : unitInterval) : ℝ) = 0 from rfl), sub_zero,
        Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero]
      exact (γ p.2).2
    have ha := hγ p.2
    have hb := hδ p.2 ht0 ht1
    have hu' : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (by
      intro h
      exact hu (Subtype.ext h.symm))
    have hp : 0 < ε * ((1 - (p.1 : ℝ)) * (γ p.2 : ℂ).im +
        (p.1 : ℝ) * (δ p.2 : ℂ).im) := by
      have hh := add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr p.1.2.2) ha) (mul_pos hu' hb)
      nlinarith
    intro hz
    have hz0 := hA _ hz
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] at hz0
    rw [hz0, mul_zero] at hp
    exact (lt_irrefl 0) hp
  refine ⟨{
    toFun := fun p => ⟨_, hav p⟩
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    apply Subtype.ext
    simp only [(show ((0 : unitInterval) : ℝ) = 0 from rfl), sub_zero, Complex.ofReal_one, Complex.ofReal_zero,
      one_mul, zero_mul, add_zero]
    rfl
  · intro t
    apply Subtype.ext
    simp only [(show ((1 : unitInterval) : ℝ) = 1 from rfl), sub_self, Complex.ofReal_zero, Complex.ofReal_one,
      zero_mul, one_mul, zero_add]
    rfl
  · intro u t ht
    apply Subtype.ext
    change (((1 - (u : ℝ) : ℝ) : ℂ) * (γ t : ℂ) +
      ((u : ℝ) : ℂ) * (δ t : ℂ)) = (γ t : ℂ)
    rcases ht with ht | ht
    · rw [ht, γ.source, δ.source]
      exact hsum u _
    · have ht' : t = 1 := Set.mem_singleton_iff.mp ht
      rw [ht', γ.target, δ.target]
      exact hsum u _

#print axioms peripheral_halfplane_paths_homotopic
end HodgeLean.Foundations.Program.G34Native
