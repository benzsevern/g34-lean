module

public import HodgeLean.Foundations.Program.RelativeFrameFamilyBase

@[expose] public section

noncomputable section
open Set Manifold Filter Topology
open scoped ContDiff
namespace HodgeLean.Foundations.Program

theorem rf7_rootMap_pow (n : ℕ) (hn : 1 ≤ n) (ε u : ℂ) (hu : u ≠ 0) :
    rf4_rootMap n ε u ^ n = u ^ n - ε := by
  rw [rf4_rootMap, mul_pow, Complex.cpow_nat_inv_pow _ (by omega : n ≠ 0),
    zpow_neg, zpow_natCast]
  field_simp

set_option backward.isDefEq.respectTransparency false in
theorem rf7_rootMap_continuous {X : Type*} [TopologicalSpace X]
    (n : ℕ) (hn : 1 ≤ n) (ε u : X → ℂ) (hε : Continuous ε) (hu : Continuous u)
    (hu0 : ∀ x, u x ≠ 0) (hsmall : ∀ x, ‖ε x‖ < ‖u x‖ ^ n) :
    Continuous (fun x ↦ rf4_rootMap n (ε x) (u x)) := by
  have hz := hu.zpow₀ (-(n : ℤ)) (fun x ↦ Or.inl (hu0 x))
  apply hu.mul
  apply (continuous_const.sub (hε.mul hz)).cpow continuous_const
  intro x
  have hp : 0 < ‖u x‖ ^ n := pow_pos (norm_pos_iff.mpr (hu0 x)) n
  have hh : ‖-ε x * u x ^ (-(n : ℤ))‖ < 1 := by
    rw [norm_mul, norm_neg, norm_zpow, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv, div_lt_one hp]
    exact hsmall x
  change 1 - ε x * u x ^ (-(n : ℤ)) ∈ Complex.slitPlane
  convert Complex.mem_slitPlane_of_norm_lt_one hh using 1 <;> ring

end HodgeLean.Foundations.Program
