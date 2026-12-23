module

public import HodgeLean.Foundations.Library.Representation.SupplierInductionOperations

/-! Subgroups of products with coprime factor orders. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A subgroup of a product with coprime factor orders contains each coordinate part.
Source: Nat.chineseRemainder; pow_eq_pow_of_modEq; pow_card_eq_one'. -/
theorem supplier_coprime_coordinate_mem {A B : Type*} [Group A] [Group B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) (K : Subgroup (A × B))
    (x : A) (y : B) (hxy : (x, y) ∈ K) : (x, 1) ∈ K ∧ (1, y) ∈ K := by
  let n := Nat.chineseRemainder hcop 1 0
  have hx : x ^ n.val = x := by
    simpa only [pow_one] using pow_eq_pow_of_modEq n.property.1 (pow_card_eq_one' (x := x))
  have hy : y ^ n.val = 1 := by
    simpa only [pow_zero] using pow_eq_pow_of_modEq n.property.2 (pow_card_eq_one' (x := y))
  have hp : (x, y) ^ n.val = (x, 1) := by
    exact Prod.ext hx hy
  have hfirst : (x, 1) ∈ K := hp ▸ K.pow_mem hxy n.val
  refine ⟨hfirst, ?_⟩
  have hm := K.mul_mem (K.inv_mem hfirst) hxy
  simpa only [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel, inv_one, one_mul] using hm

/-- Every subgroup of a coprime-order product is the product of its projections.
Source: Nat.chineseRemainder; pow_card_eq_one' (coordinate separation). -/
theorem supplier_coprime_subgroup_eq_product {A B : Type*} [Group A] [Group B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) (K : Subgroup (A × B)) :
    K = (K.map (MonoidHom.fst A B)).prod (K.map (MonoidHom.snd A B)) := by
  ext ⟨x, y⟩
  constructor
  · intro hxy
    exact ⟨⟨(x, y), hxy, rfl⟩, ⟨(x, y), hxy, rfl⟩⟩
  · rintro ⟨⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩
    have hfirst := (supplier_coprime_coordinate_mem hcop K a.1 a.2 ha).1
    have hsecond := (supplier_coprime_coordinate_mem hcop K b.1 b.2 hb).2
    have hm := K.mul_mem hfirst hsecond
    change a.1 = x at hea
    change b.2 = y at heb
    simpa only [Prod.mk_mul_mk, mul_one, one_mul, hea, heb] using hm

end HodgeLean.Foundations.Program.G34Native
