module

public import HodgeLean.Foundations.Program.G34Native.EquivariantCharacterLifting

@[expose] public section

/-! # Universal coefficients for equivariant cellular cohomology -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix
namespace HodgeLean.Foundations.Program.G34Native
variable {G K ι : Type} [Group G] [Fintype G] [Field K] [Fintype ι] [DecidableEq ι]
  {r : ℕ} (σ : G →* Matrix ι ι K) (g : Fin r → G)

/-- The vector space of characters of integral homology with the original deck covariance.
Source: Brown, Cohomology of Groups, Ch. III, §5; Hatcher, §3.1. -/
def equivariantHomologyCharacters : Submodule K (hg2_H1 ℤ g →ₗ[ℤ] (ι → K)) where
  carrier := {χ | ∀ h z, χ (hg2_H1act ℤ g h z) = σ h *ᵥ χ z}
  zero_mem' := by intro h z; simp only [LinearMap.zero_apply, Matrix.mulVec_zero]
  add_mem' := by
    intro a b ha hb h z
    simp only [LinearMap.add_apply, ha h z, hb h z, Matrix.mulVec_add]
  smul_mem' := by
    intro a b hb h z
    simp only [LinearMap.smul_apply, hb h z, Matrix.mulVec_smul]

/-- The image of actual cocycle evaluation is precisely the equivariant characters.
Source: Hatcher, §3.1, universal coefficients; Brown, Ch. III, §5. -/
theorem equivariantCellularCharacters_range
    (hp : (List.ofFn g).prod = 1) (hG : (Fintype.card G : K) ≠ 0) :
    LinearMap.range (equivariantCellularCharacters σ g) =
      equivariantHomologyCharacters σ g := by
  apply le_antisymm
  · rintro χ ⟨c, rfl⟩
    exact equivariantCellularCharacters_act σ g c
  · intro χ hχ
    obtain ⟨c, hc⟩ := equivariantCharacter_lift σ g hp hG χ hχ
    exact ⟨Submodule.Quotient.mk c, hc⟩

/-- Universal coefficients as a linear equivalence, retaining actual evaluation
on integral cellular cycles. The inverse comes from coordinate lifts and averaging.
Source: Hatcher, §3.1; Brown, Ch. III, §5. -/
def equivariantCellularCharacterEquiv
    (hp : (List.ofFn g).prod = 1) (hG : (Fintype.card G : K) ≠ 0) :
    hg_eqH1 σ g ≃ₗ[K] equivariantHomologyCharacters σ g :=
  LinearEquiv.ofBijective
    ((equivariantCellularCharacters σ g).codRestrict (equivariantHomologyCharacters σ g)
      (fun c => equivariantCellularCharacters_act σ g c))
    ⟨fun a b hab => equivariantCellularCharacters_injective σ g hp hG
        (congrArg Subtype.val hab), by
      intro χ
      obtain ⟨c, hc⟩ := equivariantCharacter_lift σ g hp hG χ.1 χ.2
      exact ⟨Submodule.Quotient.mk c, Subtype.ext hc⟩⟩

/-- The equivalence retains the exact evaluation of the supplied cocycle.
Source: the quotient evaluation construction. -/
theorem equivariantCellularCharacterEquiv_mk
    (hp : (List.ofFn g).prod = 1) (hG : (Fintype.card G : K) ≠ 0)
    (c : hg_eqCocycles σ g) (z : LinearMap.ker (hg2_bd1 ℤ g)) :
    (equivariantCellularCharacterEquiv σ g hp hG (Submodule.Quotient.mk c)).1
      (Submodule.Quotient.mk z) = hg6_pairVec c.1 z.1 :=
  hg6_evalVec_mk σ g c z

#print axioms equivariantHomologyCharacters
#print axioms equivariantCellularCharacters_range
#print axioms equivariantCellularCharacterEquiv
#print axioms equivariantCellularCharacterEquiv_mk
end HodgeLean.Foundations.Program.G34Native
