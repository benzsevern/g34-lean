module

public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-! Fixed point counts for an element annihilated by a prime power. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The fixed points of a p-power torsion element have the cardinality of the acted-on set
 modulo p.
Source: Serre, Linear Representations of Finite Groups, §10.3; Mathlib, IsPGroup.card_modEq_card_fixedPoints. -/
theorem supplier_primePower_fixedPoints_modEq {G α : Type*} [Group G] [Finite α]
    [MulAction G α] (p : ℕ) [Fact p.Prime] (a : G) {n : ℕ} (ha : a ^ p ^ n = 1) :
    Nat.card α ≡ Nat.card {x : α // a • x = x} [MOD p] := by
  have hP : IsPGroup p (Subgroup.zpowers a) := by
    apply IsPGroup.of_card_dvd_pow (n := n)
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one ha
  have hfixed (x : α) : a • x = x ↔
      x ∈ MulAction.fixedPoints (Subgroup.zpowers a) α := by
    constructor
    · intro hx
      have hle : Subgroup.zpowers a ≤ MulAction.stabilizer G x :=
        Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hx)
      intro g
      exact MulAction.mem_stabilizer_iff.mp (hle g.property)
    · intro hx
      exact hx ⟨a, Subgroup.mem_zpowers a⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hfixed)]
  exact hP.card_modEq_card_fixedPoints α

end HodgeLean.Foundations.Program.G34Native
