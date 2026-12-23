module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierCommutingProduct
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierPrimePartTransport

@[expose] public section

/-! Cyclic factors and Sylow subgroups inside element centralizers. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A subgroup of the centralizer commutes with every power of the central element.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_centralizer_zpowers_commute {G : Type*} [Group G] (s : G)
    (P : Subgroup G) (hP : P ≤ Subgroup.centralizer ({s} : Set G))
    (c : Subgroup.zpowers s) (u : P) : Commute (c : G) (u : G) := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp c.property
  have hsu : Commute s (u : G) :=
    (Subgroup.mem_centralizer_singleton_iff.mp (hP u.property)).symm
  rw [← hn]
  exact hsu.zpow_left n

/-- The cyclic prime-free subgroup and a centralizer p-subgroup give an elementary image.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_centralizer_product_elementary {G : Type*} [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) (s : G) (hs : ¬ p ∣ orderOf s)
    (P : Subgroup G) (hP : IsPGroup p P)
    (hZ : P ≤ Subgroup.centralizer ({s} : Set G)) :
    ∃ C' P' : Subgroup
      (supplierCommutingProductHom (Subgroup.zpowers s) P
        (supplier_centralizer_zpowers_commute s P hZ)).range,
      IsCyclic C' ∧ IsPGroup p P' ∧ Nat.Coprime (Nat.card C') p ∧
        Nonempty (C' × P' ≃*
          (supplierCommutingProductHom (Subgroup.zpowers s) P
            (supplier_centralizer_zpowers_commute s P hZ)).range) := by
  apply supplier_commuting_product_elementary p _ _ _ inferInstance hP
  rw [Nat.card_zpowers]
  exact (hp.coprime_iff_not_dvd.mpr hs).symm

end HodgeLean.Foundations.Program.G34Native
