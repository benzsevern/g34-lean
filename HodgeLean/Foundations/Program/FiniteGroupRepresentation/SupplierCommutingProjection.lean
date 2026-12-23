module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierCommutingProduct

@[expose] public section

/-! Projections from internal commuting products. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The first-factor projection on the image of an injective commuting product. -/
def supplierCommutingProjection {G : Type*} [Group G] (C P : Subgroup G)
    (hcomm : ∀ c : C, ∀ u : P, Commute (c : G) (u : G)) (hd : Disjoint C P) :
    (supplierCommutingProductHom C P hcomm).range →* C :=
  (MonoidHom.fst C P).comp
    (MonoidHom.ofInjective (supplier_commutingProduct_injective C P hcomm hd)).symm.toMonoidHom

/-- The internal projection recovers the first coordinate of a product.
Source: Serre, Linear Representations of Finite Groups, §10.1. -/
theorem supplier_commutingProjection_product {G : Type*} [Group G] (C P : Subgroup G)
    (hcomm : ∀ c : C, ∀ u : P, Commute (c : G) (u : G)) (hd : Disjoint C P)
    (c : C) (u : P) :
    supplierCommutingProjection C P hcomm hd
      ⟨(c : G) * (u : G), ⟨(c, u), rfl⟩⟩ = c := by
  change ((MonoidHom.ofInjective
    (supplier_commutingProduct_injective C P hcomm hd)).symm
      ((MonoidHom.ofInjective
        (supplier_commutingProduct_injective C P hcomm hd)) (c, u))).1 = c
  rw [MulEquiv.symm_apply_apply]

end HodgeLean.Foundations.Program.G34Native
