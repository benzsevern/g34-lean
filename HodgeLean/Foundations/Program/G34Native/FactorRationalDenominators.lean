module

public import HodgeLean.Foundations.Program.G34Native.FactorPairingRowsSpan

@[expose] public section

/-! # Clearing rational denominators in an additive lattice image -/
set_option maxHeartbeats 200000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every vector in the rational span of an additive lattice image has a nonzero
integer multiple in that same image.
Source: Bourbaki, Algebra, Ch. II, §3; localization from ℤ to ℚ. -/
theorem integer_multiple_of_rational_span
    {L V : Type} [AddCommGroup L] [AddCommGroup V] [Module ℚ V]
    (i : L →+ V) (hi : Submodule.span ℚ (Set.range i) = ⊤) (v : V) :
    ∃ (n : ℤ) (x : L), n ≠ 0 ∧ n • v = i x := by
  have hv : v ∈ Submodule.span ℚ (Set.range i) := by rw [hi]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨x, rfl⟩ := hw
      exact ⟨1, x, by norm_num, one_smul _ _⟩
  | zero => exact ⟨1, 0, by norm_num, by rw [smul_zero, map_zero]⟩
  | add u w hu hw ihu ihw =>
      obtain ⟨n, x, hn, hx⟩ := ihu
      obtain ⟨m, y, hm, hy⟩ := ihw
      refine ⟨n * m, m • x + n • y, mul_ne_zero hn hm, ?_⟩
      rw [map_add, map_zsmul, map_zsmul, ← hx, ← hy, smul_add, mul_smul]
      rw [smul_comm n m u, mul_smul]
  | smul q w hw ih =>
      obtain ⟨n, x, hn, hx⟩ := ih
      refine ⟨n * q.den, q.num • x, mul_ne_zero hn (Int.natCast_ne_zero.mpr q.den_ne_zero), ?_⟩
      rw [map_zsmul, ← hx]
      simp only [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_mul, Int.cast_natCast]
      have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
        have h := (div_eq_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp q.num_div_den
        exact (mul_comm _ _).trans h.symm
      rw [mul_assoc, hq, mul_comm]

end HodgeLean.Foundations.Program.G34Native
