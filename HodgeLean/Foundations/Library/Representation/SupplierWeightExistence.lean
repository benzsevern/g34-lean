module

public import HodgeLean.Foundations.Library.Representation.SupplierWeightSpaces
public import HodgeLean.Foundations.Library.Representation.SupplierCommonEigenvector

/-! Construction of units-valued weights from common eigenvectors. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- The eigenvalues of a group action along a fixed nonzero line form a linear character.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_character_of_common_vector (ρ : Representation k G V) (A : Subgroup G)
    (v : V) (hv : v ≠ 0) (heig : ∀ a : A, ∃ c : k, ρ a v = c • v) :
    ∃ χ : A →* kˣ, ∀ a : A, ρ a v = (χ a : k) • v := by
  classical
  choose c hc using heig
  have hc0 (a : A) : c a ≠ 0 := by
    intro hz
    have hid : ρ ((a : G)⁻¹) (ρ a v) = v := by
      change (ρ ((a : G)⁻¹) * ρ (a : G)) v = v
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [hc a, hz, zero_smul, map_zero] at hid
    exact hv hid.symm
  have hc1 : c 1 = 1 := by
    apply smul_left_injective k hv
    change c 1 • v = (1 : k) • v
    rw [← hc 1]
    simp only [OneMemClass.coe_one, map_one, Module.End.one_apply, one_smul]
  have hcmul (a b : A) : c (a * b) = c a * c b := by
    apply smul_left_injective k hv
    change c (a * b) • v = (c a * c b) • v
    rw [← hc (a * b), Subgroup.coe_mul, map_mul, Module.End.mul_apply,
      hc b, map_smul, hc a, smul_smul, mul_comm (c b) (c a)]
  let χ : A →* kˣ :=
    { toFun := fun a => Units.mk0 (c a) (hc0 a)
      map_one' := Units.ext hc1
      map_mul' := fun a b => Units.ext (hcmul a b) }
  exact ⟨χ, hc⟩

/-- Commuting subgroup action operators supply a nonzero character weight, even if
 the subgroup itself is noncommutative.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16
(the common-weight construction). -/
theorem supplier_exists_weight_of_commuting [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (ρ : Representation k G V) (A : Subgroup G)
    (hcomm : ∀ a b : A, Commute (ρ (a : G)) (ρ (b : G))) :
    ∃ (χ : A →* kˣ) (v : V), v ≠ 0 ∧ v ∈ supplierWeightSpace ρ A χ := by
  obtain ⟨v, hv, heig⟩ := supplier_common_eigenvector (fun a : A => ρ (a : G)) hcomm
  obtain ⟨χ, hχ⟩ := supplier_character_of_common_vector ρ A v hv heig
  exact ⟨χ, v, hv, (supplier_mem_weightSpace ρ A χ v).mpr hχ⟩

/-- A commutative subgroup acting on a nonzero finite-dimensional space has a nonzero weight.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16
(the initial weight for an abelian normal subgroup). -/
theorem supplier_exists_weight [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (ρ : Representation k G V) (A : Subgroup G) [IsMulCommutative A] :
    ∃ (χ : A →* kˣ) (v : V), v ≠ 0 ∧ v ∈ supplierWeightSpace ρ A χ := by
  have hcomm (a b : A) : Commute (ρ (a : G)) (ρ (b : G)) := by
    change ρ (a : G) * ρ (b : G) = ρ (b : G) * ρ (a : G)
    rw [← map_mul, ← map_mul]
    exact congrArg ρ (congrArg Subtype.val (mul_comm' a b))
  exact supplier_exists_weight_of_commuting ρ A hcomm

end HodgeLean.Foundations.Program.G34Native
