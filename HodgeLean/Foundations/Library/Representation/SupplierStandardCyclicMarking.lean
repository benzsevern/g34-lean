module

public import HodgeLean.Foundations.Library.Representation.FiniteCharacterSurjective
public import HodgeLean.Foundations.Library.Representation.SupplierSigmaCoordinate

@[expose] public section

/-! # Standard cyclic markings in the retained Brauer certificate interface -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type*} [Group G] [Fintype G]
attribute [local instance] Fintype.ofFinite

/-- The standard root character at the actual finite order of χ.
Source: G34 v1.5, §4.1, branch exponents with respect to a generator. -/
def supplierStdAddChar (H : Subgroup G) [Fintype H] (χ : H →* ℂˣ) :
    AddChar (ZMod (orderOf χ)) ℂ := by
  let : NeZero (orderOf χ) := ⟨(supplier_character_order H χ).1.ne'⟩
  exact ZMod.stdAddChar

/-- Every subgroup character has a standard cyclic marking at its original order.
Source: Serre, Linear Representations of Finite Groups, §1.1;
`finiteCharacterMarking`. -/
def supplierStandardCyclicMarking (H : Subgroup G) (χ : H →* ℂˣ) :
    H →* Multiplicative (ZMod (orderOf χ)) :=
  letI : NeZero (orderOf χ) := ⟨(supplier_character_order H χ).1.ne'⟩
  finiteCharacterMarking χ

/-- The standard marking supplies exactly the character equation used by
`supplier_real_branch_certificate`, including its specified exponential generator.
Source: G34 v1.5, §4.1; `finiteCharacterMarking_value`. -/
theorem supplierStandardCyclicMarking_value (H : Subgroup G) (χ : H →* ℂˣ) (h : H) :
    (χ h : ℂ) = supplierStdAddChar H χ
      (Multiplicative.toAdd (supplierStandardCyclicMarking H χ h)) := by
  letI : NeZero (orderOf χ) := ⟨(supplier_character_order H χ).1.ne'⟩
  exact finiteCharacterMarking_value χ h

/-- The cyclic quotient has the full order of the original subgroup character.
Source: G34 v1.5, §4.1; `finiteCharacterMarking_surjective`. -/
theorem supplierStandardCyclicMarking_surjective (H : Subgroup G) (χ : H →* ℂˣ) :
    Function.Surjective (supplierStandardCyclicMarking H χ) := by
  letI : NeZero (orderOf χ) := ⟨(supplier_character_order H χ).1.ne'⟩
  exact finiteCharacterMarking_surjective χ

/-- The quotient kernel is that of the same character, without an auxiliary quotient.
Source: G34 v1.5, §4.1; `finiteCharacterMarking_kernel`. -/
theorem supplierStandardCyclicMarking_kernel (H : Subgroup G) (χ : H →* ℂˣ) :
    (supplierStandardCyclicMarking H χ).ker = χ.ker := by
  letI : NeZero (orderOf χ) := ⟨(supplier_character_order H χ).1.ne'⟩
  exact finiteCharacterMarking_kernel χ

/-- Inverse embeddings reverse cyclic coordinates under the same standard generator.
Source: G34 v1.5, §4.2, last paragraph; Serre, §1.1. -/
theorem supplierStandardCyclicMarking_inverse (H : Subgroup G) (χ : H →* ℂˣ) (h : H) :
    supplierStandardCyclicMarking H χ h⁻¹ = (supplierStandardCyclicMarking H χ h)⁻¹ :=
  map_inv _ _

#print axioms supplierStandardCyclicMarking
#print axioms supplierStandardCyclicMarking_value
#print axioms supplierStandardCyclicMarking_surjective
#print axioms supplierStandardCyclicMarking_kernel
#print axioms supplierStandardCyclicMarking_inverse
end HodgeLean.Foundations.Program.G34Native
