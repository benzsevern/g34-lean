module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierCommutingProduct

@[expose] public section

/-! The index of a commuting product containing a Sylow subgroup. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Each factor is contained in the image of the commuting product map.
Source: Serre, Linear Representations of Finite Groups, §10.1. -/
theorem supplier_commutingProduct_factor_le {G : Type*} [Group G] (C P : Subgroup G)
    (hcomm : ∀ c : C, ∀ u : P, Commute (c : G) (u : G)) :
    C ≤ (supplierCommutingProductHom C P hcomm).range ∧
      P ≤ (supplierCommutingProductHom C P hcomm).range := by
  constructor
  · intro c hc
    exact ⟨(⟨c, hc⟩, 1), mul_one c⟩
  · intro u hu
    exact ⟨(1, ⟨u, hu⟩), one_mul u⟩

/-- A commuting product containing a Sylow subgroup has index prime to p.
Source: Serre, Linear Representations of Finite Groups, §10.3; Sylow's index theorem. -/
theorem supplier_commutingProduct_sylow_index {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (C : Subgroup G) (P : Sylow p G)
    (hcomm : ∀ c : C, ∀ u : (P : Subgroup G), Commute (c : G) (u : G)) :
    ¬ p ∣ (supplierCommutingProductHom C (P : Subgroup G) hcomm).range.index := by
  intro he
  exact P.not_dvd_index (he.trans
    (Subgroup.index_dvd_of_le (supplier_commutingProduct_factor_le C _ hcomm).2))

end HodgeLean.Foundations.Program.G34Native
