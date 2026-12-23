module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierCentralizerSylow
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierCommutingProjection

@[expose] public section

/-! The cyclic projection on a centralizer elementary subgroup. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Projection from a centralizer elementary subgroup to its cyclic prime-free factor. -/
def supplierCentralizerProjection {G : Type*} [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) (s : G) (hs : ¬ p ∣ orderOf s)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) :
    supplierCentralizerElementary p s P →* Subgroup.zpowers s :=
  supplierCommutingProjection _ _
    (supplier_centralizer_zpowers_commute s _ (supplier_centralizerSylow_le p s P))
    ((IsPGroup.card (G := Subgroup.zpowers s)).disjoint_of_coprime
      (P.isPGroup'.map _) (by
        rw [Nat.card_zpowers]
        exact (hp.coprime_iff_not_dvd.mpr hs).symm))

/-- The cyclic coordinate is the actual prime-free part in the ambient group.
Source: Serre, Linear Representations of Finite Groups, §10.3, commuting factorization. -/
theorem supplier_centralizerProjection_primeFreePart {G : Type*} [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) (s : G) (hs : ¬ p ∣ orderOf s)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G)))
    (h : supplierCentralizerElementary p s P) :
    supplierPrimeFreePart p hp (h : G) =
      (supplierCentralizerProjection p hp s hs P h : G) := by
  obtain ⟨⟨c, u⟩, he⟩ := h.property
  have hh : h = ⟨(c : G) * (u : G), ⟨(c, u), rfl⟩⟩ := Subtype.ext he.symm
  rw [hh]
  have hq : supplierCentralizerProjection p hp s hs P
      ⟨(c : G) * (u : G), ⟨(c, u), rfl⟩⟩ = c :=
    supplier_commutingProjection_product _ _ _ _ c u
  rw [hq]
  have hc : ¬ p ∣ orderOf (c : G) := by
    intro hd
    have hd' : orderOf (c : G) ∣ Nat.card (Subgroup.zpowers s) := by
      rw [Subgroup.orderOf_coe]
      exact orderOf_dvd_natCard c
    exact hs (hd.trans (by simpa only [Nat.card_zpowers] using hd'))
  obtain ⟨n, hn⟩ := (P.isPGroup'.map
    (Subgroup.centralizer ({s} : Set G)).subtype) u
  have hu : (u : G) ^ p ^ n = 1 := by
    exact congrArg Subtype.val hn
  exact supplier_primeFreePart_of_commuting p hp
    (supplier_centralizer_zpowers_commute s _ (supplier_centralizerSylow_le p s P) c u) hc hu

end HodgeLean.Foundations.Program.G34Native
