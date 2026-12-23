module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierPrimeFixedPoints
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-! Prime-to-p counts of fixed cosets above a Sylow subgroup. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The cosets fixed by a p-power element are prime to p whenever the subgroup contains
 a Sylow p-subgroup.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_sylow_fixedCosets_not_dvd {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (P : Sylow p G) (H : Subgroup G)
    (hPH : (P : Subgroup G) ≤ H) (a : G) {n : ℕ} (ha : a ^ p ^ n = 1) :
    ¬ p ∣ Nat.card {q : G ⧸ H // a • q = q} := by
  have hmod := supplier_primePower_fixedPoints_modEq (α := G ⧸ H) p a ha
  intro hd
  have hi : p ∣ H.index := by
    rw [Subgroup.index_eq_card]
    exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  exact P.not_dvd_index (hi.trans (Subgroup.index_dvd_of_le hPH))

end HodgeLean.Foundations.Program.G34Native
