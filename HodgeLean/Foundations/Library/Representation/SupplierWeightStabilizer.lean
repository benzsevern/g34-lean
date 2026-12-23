module

public import HodgeLean.Foundations.Library.Representation.SupplierWeightSpaces

/-! The inertia subgroup of a normal-subgroup character. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {k G : Type*} [Field k] [Group G]

/-- The identity acts trivially on subgroup weights.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_conjugateWeight_one (A : Subgroup G) [A.Normal] (χ : A →* kˣ) :
    supplierConjugateWeight A χ 1 = χ := by
  ext a
  change (χ ((MulAut.conjNormal (1 : G)).symm a) : k) = (χ a : k)
  apply congrArg (fun x : A => (χ x : k))
  apply Subtype.ext
  simp only [MulAut.conjNormal_symm_apply, inv_one, one_mul, mul_one]

/-- The inertia subgroup consists of elements preserving the subgroup character.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
def supplierWeightStabilizer (A : Subgroup G) [A.Normal] (χ : A →* kˣ) : Subgroup G where
  carrier := {g | supplierConjugateWeight A χ g = χ}
  one_mem' := supplier_conjugateWeight_one A χ
  mul_mem' := by
    intro g h hg hh
    change supplierConjugateWeight A χ g = χ at hg
    change supplierConjugateWeight A χ h = χ at hh
    change supplierConjugateWeight A χ (g * h) = χ
    rw [← supplier_conjugateWeight_mul, hh, hg]
  inv_mem' := by
    intro g hg
    change supplierConjugateWeight A χ g = χ at hg
    have h := supplier_conjugateWeight_mul A χ g⁻¹ g
    rw [hg, inv_mul_cancel, supplier_conjugateWeight_one] at h
    exact h

/-- A moved weight gives a proper inertia subgroup.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_weightStabilizer_ne_top (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (g : G) (hg : supplierConjugateWeight A χ g ≠ χ) : supplierWeightStabilizer A χ ≠ ⊤ := by
  intro htop
  have hm : g ∈ supplierWeightStabilizer A χ := by rw [htop]; exact Subgroup.mem_top _
  exact hg hm

end HodgeLean.Foundations.Program.G34Native
