module

public import HodgeLean.Papers.PapersSupplyDefs
public import Mathlib.RepresentationTheory.Coinduced

@[expose] public section

/-! Representatives and factors for the right-coset model of coinduction. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The subgroup factor in the decomposition of an element relative to its right coset.
Source: Serre, Linear Representations of Finite Groups, §7.1, coset representatives. -/
def supplierRightCosetFactor {G : Type*} [Group G] (H : Subgroup G) (g : G) : H :=
  ⟨g * (Quotient.out (Quotient.mk'' g : Quotient (QuotientGroup.rightRel H)))⁻¹,
    QuotientGroup.rightRel_apply.mp
      (Quotient.eq''.mp (Quotient.out_eq' (Quotient.mk'' g)))⟩

/-- The subgroup factor followed by its chosen right-coset representative recovers the element.
Source: Serre, Linear Representations of Finite Groups, §7.1, coset decomposition. -/
theorem supplier_rightCosetFactor_mul_out {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    (supplierRightCosetFactor H g : G) *
      Quotient.out (Quotient.mk'' g : Quotient (QuotientGroup.rightRel H)) = g := by
  simp only [supplierRightCosetFactor, inv_mul_cancel_right]

/-- Left multiplication by a subgroup element preserves the corresponding right coset.
Source: Mathlib, QuotientGroup.rightRel_apply. -/
theorem supplier_rightCoset_mk_mul {G : Type*} [Group G] (H : Subgroup G) (h : H) (g : G) :
    (Quotient.mk'' ((h : G) * g) : Quotient (QuotientGroup.rightRel H)) = Quotient.mk'' g := by
  apply Quotient.sound'
  apply QuotientGroup.rightRel_apply.mpr
  simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using H.inv_mem h.property

/-- The chosen representative has trivial subgroup factor.
Source: Serre, Linear Representations of Finite Groups, §7.1, coset decomposition. -/
theorem supplier_rightCosetFactor_out {G : Type*} [Group G] (H : Subgroup G)
    (q : Quotient (QuotientGroup.rightRel H)) : supplierRightCosetFactor H q.out = 1 := by
  apply Subtype.ext
  simp only [supplierRightCosetFactor, Quotient.out_eq', mul_inv_cancel, OneMemClass.coe_one]

/-- Left multiplication by a subgroup element multiplies the chosen factor by that element.
Source: Serre, Linear Representations of Finite Groups, §7.1, coset decomposition. -/
theorem supplier_rightCosetFactor_mul {G : Type*} [Group G] (H : Subgroup G) (h : H) (g : G) :
    supplierRightCosetFactor H ((h : G) * g) = h * supplierRightCosetFactor H g := by
  apply Subtype.ext
  change ((h : G) * g) *
    (Quotient.out (Quotient.mk'' ((h : G) * g) : Quotient (QuotientGroup.rightRel H)))⁻¹ =
      (h : G) * (g * (Quotient.out (Quotient.mk'' g : Quotient (QuotientGroup.rightRel H)))⁻¹)
  rw [supplier_rightCoset_mk_mul]
  exact mul_assoc _ _ _

/-- A group element is equivalent to its subgroup factor and right coset.
Source: Serre, Linear Representations of Finite Groups, §7.1, coset decomposition. -/
def supplierRightCosetEquiv {G : Type*} [Group G] (H : Subgroup G) :
    G ≃ H × Quotient (QuotientGroup.rightRel H) where
  toFun g := (supplierRightCosetFactor H g, Quotient.mk'' g)
  invFun z := (z.1 : G) * z.2.out
  left_inv := supplier_rightCosetFactor_mul_out H
  right_inv := by
    rintro ⟨h, q⟩
    apply Prod.ext
    · change supplierRightCosetFactor H ((h : G) * q.out) = h
      rw [supplier_rightCosetFactor_mul, supplier_rightCosetFactor_out, mul_one]
    · change (Quotient.mk'' ((h : G) * q.out) : Quotient (QuotientGroup.rightRel H)) = q
      rw [supplier_rightCoset_mk_mul, Quotient.out_eq']

end HodgeLean.Foundations.Program.G34Native
