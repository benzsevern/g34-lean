module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierElementarySubgroups

@[expose] public section

/-! The subgroup product map for commuting factors. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Multiplication of elementwise commuting subgroups is a homomorphism from their product.
Source: Serre, Linear Representations of Finite Groups, §10.1, elementary product subgroups. -/
def supplierCommutingProductHom {G : Type*} [Group G] (C P : Subgroup G)
    (hcomm : ∀ c : C, ∀ u : P, Commute (c : G) (u : G)) : C × P →* G where
  toFun z := (z.1 : G) * (z.2 : G)
  map_one' := by simp
  map_mul' := by
    rintro ⟨c, u⟩ ⟨d, v⟩
    change ((c : G) * (d : G)) * ((u : G) * (v : G)) =
      ((c : G) * (u : G)) * ((d : G) * (v : G))
    calc
      _ = (c : G) * ((d : G) * (u : G)) * (v : G) := by group
      _ = (c : G) * ((u : G) * (d : G)) * (v : G) := by rw [(hcomm d u).eq]
      _ = _ := by group

/-- The commuting product map is injective when the subgroup factors intersect trivially.
Source: Serre, Linear Representations of Finite Groups, §10.1, direct product subgroups. -/
theorem supplier_commutingProduct_injective {G : Type*} [Group G] (C P : Subgroup G)
    (hcomm : ∀ c : C, ∀ u : P, Commute (c : G) (u : G)) (hd : Disjoint C P) :
    Function.Injective (supplierCommutingProductHom C P hcomm) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨c, u⟩ he
  change (c : G) * (u : G) = 1 at he
  have hcu : (c : G) = (u : G)⁻¹ := eq_inv_iff_mul_eq_one.mpr he
  have hcP : (c : G) ∈ P := by rw [hcu]; exact P.inv_mem u.property
  have hc1 : (c : G) = 1 := Subgroup.disjoint_def.mp hd c.property hcP
  rw [hc1, one_mul] at he
  exact Prod.ext (Subtype.ext hc1) (Subtype.ext he)

/-- Commuting cyclic and p-group subgroups with coprime orders give the retained elementary
 presentation inside the image of their product map.
Source: Serre, Linear Representations of Finite Groups, §10.1. -/
theorem supplier_commuting_product_elementary {G : Type*} [Group G] (p : ℕ)
    (C P : Subgroup G) (hcomm : ∀ c : C, ∀ u : P, Commute (c : G) (u : G))
    (hC : IsCyclic C) (hP : IsPGroup p P) (hcop : Nat.Coprime (Nat.card C) p) :
    ∃ C' P' : Subgroup (supplierCommutingProductHom C P hcomm).range,
      IsCyclic C' ∧ IsPGroup p P' ∧ Nat.Coprime (Nat.card C') p ∧
        Nonempty (C' × P' ≃* (supplierCommutingProductHom C P hcomm).range) := by
  have hd : Disjoint C P := (IsPGroup.card (G := C)).disjoint_of_coprime hP hcop
  let e := MonoidHom.ofInjective (supplier_commutingProduct_injective C P hcomm hd)
  obtain ⟨C', P', hC', hP', hc', he'⟩ := supplier_elementary_product p hC hP hcop
  exact supplier_elementary_transport e p C' P' hC' hP' hc' he'

end HodgeLean.Foundations.Program.G34Native
