module

public import HodgeLean.Foundations.Program.G34Native.FactorRationalDenominators

@[expose] public section

/-! # Pairing transport beyond integral character rows -/
set_option maxHeartbeats 200000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A pairing identity for integral lattice rows extends to all rational vectors
with the same character marking and the same scale, by clearing denominators.
Source: Bourbaki, Algebra, Ch. II, §§2–3 and Ch. IX, §1. -/
theorem characterPairing_eq_of_integral_rows
    {L V W A : Type} [AddCommGroup L]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup A] [Module ℚ A]
    (i : L →+ V) (hi : Submodule.span ℚ (Set.range i) = ⊤)
    (E : LinearMap.BilinForm ℚ V) (C : LinearMap.BilinForm ℚ W) (c : ℚ)
    (f : W →ₗ[ℚ] A) (g : V →ₗ[ℚ] A)
    (hrows : ∀ (x y : L) (α β : W), f α = g (i x) → f β = g (i y) →
      C α β = c * E (i x) (i y))
    (u v : V) (α β : W) (ha : f α = g u) (hb : f β = g v) :
    C α β = c * E u v := by
  obtain ⟨n, x, hn, hx⟩ := integer_multiple_of_rational_span i hi u
  obtain ⟨m, y, hm, hy⟩ := integer_multiple_of_rational_span i hi v
  have hxq : (n : ℚ) • u = i x := by simpa only [Int.cast_smul_eq_zsmul] using hx
  have hyq : (m : ℚ) • v = i y := by simpa only [Int.cast_smul_eq_zsmul] using hy
  have ha' : f ((n : ℚ) • α) = g (i x) := by rw [map_smul, ha, ← hxq, map_smul]
  have hb' : f ((m : ℚ) • β) = g (i y) := by rw [map_smul, hb, ← hyq, map_smul]
  apply mul_left_cancel₀ (mul_ne_zero (Int.cast_ne_zero.mpr hn) (Int.cast_ne_zero.mpr hm) :
    (n : ℚ) * (m : ℚ) ≠ 0)
  calc
    ((n : ℚ) * (m : ℚ)) * C α β = C ((n : ℚ) • α) ((m : ℚ) • β) := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    _ = c * E (i x) (i y) := hrows x y _ _ ha' hb'
    _ = ((n : ℚ) * (m : ℚ)) * (c * E u v) := by
      rw [← hxq, ← hyq]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring

end HodgeLean.Foundations.Program.G34Native
