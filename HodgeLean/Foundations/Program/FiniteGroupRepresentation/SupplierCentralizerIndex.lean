module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierCentralizerSylow
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierCommutingProductIndex

@[expose] public section

/-! Relative indices of the selected elementary subgroups in centralizers. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The selected elementary subgroup stays inside the element centralizer.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_centralizerElementary_le {G : Type*} [Group G] (p : ℕ) (s : G)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) :
    supplierCentralizerElementary p s P ≤ Subgroup.centralizer ({s} : Set G) := by
  have hC : Subgroup.zpowers s ≤ Subgroup.centralizer ({s} : Set G) :=
    Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  rintro x ⟨⟨c, u⟩, rfl⟩
  exact (Subgroup.centralizer ({s} : Set G)).mul_mem (hC c.property)
    (supplier_centralizerSylow_le p s P u.property)

/-- The Sylow subgroup is retained when the elementary subgroup is viewed in the centralizer.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_sylow_le_centralizerElementary {G : Type*} [Group G] (p : ℕ) (s : G)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) :
    (P : Subgroup (Subgroup.centralizer ({s} : Set G))) ≤
      (supplierCentralizerElementary p s P).subgroupOf
        (Subgroup.centralizer ({s} : Set G)) := by
  intro u hu
  change (u : G) ∈ supplierCentralizerElementary p s P
  have hum : (u : G) ∈ supplierCentralizerSylow p s P := ⟨u, hu, rfl⟩
  exact ⟨(1, ⟨u, hum⟩), one_mul (u : G)⟩

/-- The relative index of the selected elementary subgroup in the centralizer is prime to p.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_centralizerElementary_index_not_dvd {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (s : G)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) :
    ¬ p ∣ ((supplierCentralizerElementary p s P).subgroupOf
      (Subgroup.centralizer ({s} : Set G))).index := by
  intro hd
  exact P.not_dvd_index (hd.trans
    (Subgroup.index_dvd_of_le (supplier_sylow_le_centralizerElementary p s P)))

end HodgeLean.Foundations.Program.G34Native
