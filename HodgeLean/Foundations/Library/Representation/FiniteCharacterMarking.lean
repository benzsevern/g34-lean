module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-! # Standard cyclic coordinates for a finite-order complex character -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations

/-- Standard additive coordinates identify all complex roots of unity, without changing
the chosen exponential generator.
Source: Serre, Linear Representations of Finite Groups, §1.1;
Mathlib `bijective_rootsOfUnityAddChar`. -/
def standardRootsCoordinates (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) ≃* rootsOfUnity n ℂ :=
  (MulEquiv.ofBijective (ZMod.rootsOfUnityAddChar n).toMonoidHom
    (by
      constructor
      · intro a b hab
        exact congrArg Multiplicative.ofAdd ((bijective_rootsOfUnityAddChar n).injective hab)
      · intro z
        obtain ⟨j, hj⟩ := (bijective_rootsOfUnityAddChar n).surjective z
        exact ⟨Multiplicative.ofAdd j, hj⟩)).trans (rootsOfUnityCircleEquiv n)

/-- The coordinate equivalence uses the standard additive character itself.
Source: the construction `standardRootsCoordinates`. -/
theorem standardRootsCoordinates_value (n : ℕ) [NeZero n] (a : Multiplicative (ZMod n)) :
    ((standardRootsCoordinates n a : ℂˣ) : ℂ) = ZMod.stdAddChar a.toAdd := rfl

variable {H : Type*} [Group H]

/-- A complex character takes values in the roots at its own order.
Source: Serre, Linear Representations of Finite Groups, §1.1; `pow_orderOf_eq_one`. -/
def characterIntoRoots (χ : H →* ℂˣ) : H →* rootsOfUnity (orderOf χ) ℂ where
  toFun h := ⟨χ h, by
    rw [mem_rootsOfUnity']
    have hp : χ h ^ orderOf χ = 1 :=
      congrArg (fun f : H →* ℂˣ => f h) (pow_orderOf_eq_one χ)
    simpa only [map_pow, map_one, Units.coeHom_apply] using congrArg (Units.coeHom ℂ) hp⟩
  map_one' := Subtype.ext (χ.map_one)
  map_mul' h k := Subtype.ext (χ.map_mul h k)

/-- Standard cyclic coordinates of a finite-order complex character.
Source: Serre, Linear Representations of Finite Groups, §1.1. -/
def finiteCharacterMarking (χ : H →* ℂˣ) [NeZero (orderOf χ)] :
    H →* Multiplicative (ZMod (orderOf χ)) :=
  (standardRootsCoordinates (orderOf χ)).symm.toMonoidHom.comp (characterIntoRoots χ)

/-- The marking retains the actual character value and its standard generator.
Source: the construction `finiteCharacterMarking`. -/
theorem finiteCharacterMarking_value (χ : H →* ℂˣ) [NeZero (orderOf χ)] (h : H) :
    (χ h : ℂ) = ZMod.stdAddChar (Multiplicative.toAdd (finiteCharacterMarking χ h)) := by
  have he := congrArg (fun z : rootsOfUnity (orderOf χ) ℂ => ((z : ℂˣ) : ℂ))
    ((standardRootsCoordinates (orderOf χ)).apply_symm_apply (characterIntoRoots χ h))
  exact he.symm.trans (standardRootsCoordinates_value _ _)

/-- The cyclic marking has the original character kernel.
Source: Serre, Linear Representations of Finite Groups, §1.1. -/
theorem finiteCharacterMarking_kernel (χ : H →* ℂˣ) [NeZero (orderOf χ)] :
    (finiteCharacterMarking χ).ker = χ.ker := by
  ext h
  change (standardRootsCoordinates (orderOf χ)).symm (characterIntoRoots χ h) = 1 ↔ χ h = 1
  rw [← map_one (standardRootsCoordinates (orderOf χ)).symm, EmbeddingLike.apply_eq_iff_eq]
  exact Subtype.ext_iff

#print axioms standardRootsCoordinates
#print axioms standardRootsCoordinates_value
#print axioms characterIntoRoots
#print axioms finiteCharacterMarking
#print axioms finiteCharacterMarking_value
#print axioms finiteCharacterMarking_kernel
end HodgeLean.Foundations
