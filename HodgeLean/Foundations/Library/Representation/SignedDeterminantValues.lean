module

public import HodgeLean.Foundations.Library.Algebra.SignedCopies
public import HodgeLean.Foundations.Library.Representation.SupplierLatticeCharacters

@[expose] public section

/-! # Signed certificates evaluated on one actual centralizer operator -/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations
open Program.G34Native
variable {G V I K B : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Fintype I] [Fintype K]

/-- Nonzero actual determinants and quaternionic signs evaluate the entire retained
lattice certificate on a single operator, including negative and zero coefficients.
Source: G34 v1.5, Proposition 4.6, step 1; `supplierSplitCharacterMap`. -/
theorem signedCopies_determinant_value_certificate
    (τ : I → FDRep ℂ G) (η : K → FDRep ℂ G) (ρ : Representation ℂ G V)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (hτ : ∀ i, rfd_det (τ i) ρ u hu ≠ 0)
    (hη : ∀ j, rfd_det (η j) ρ u hu ^ 2 = 1)
    (t : Finset B) (n : B → ℤ) (a : B → (I → ℤ) × (K → ZMod 2))
    (e : (I → ℤ) × (K → ZMod 2)) (he : e = ∑ b ∈ t, n b • a b) :
    supplierCharacterValue τ η ρ u hu e =
      ∏ c : SignedCopies t n, if 0 ≤ n c.1.val then
        supplierCharacterValue τ η ρ u hu (a c.1.val) else
        (supplierCharacterValue τ η ρ u hu (a c.1.val))⁻¹ := by
  classical
  have hy (j : K) : rfd_det (η j) ρ u hu ≠ 0 := by
    intro hz
    have hh := hη j
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hh
    exact zero_ne_one hh
  let x : I → ℂˣ := fun i => Units.mk0 _ (hτ i)
  let y : K → rootsOfUnity 2 ℂ := fun j =>
    ⟨Units.mk0 _ (hy j), by
      rw [mem_rootsOfUnity']
      exact hη j⟩
  let F : Multiplicative ((I → ℤ) × (K → ZMod 2)) →* ℂˣ :=
    (MonoidHom.eval (x, y)).comp supplierSplitCharacterMap
  have hv (b : (I → ℤ) × (K → ZMod 2)) :
      (F (Multiplicative.ofAdd b) : ℂ) = supplierCharacterValue τ η ρ u hu b := by
    simp [F, supplierSplitCharacterMap, supplierSplitCharacter, supplierSplitValue,
      supplierCharacterValue, x, y, Units.val_zpow_eq_zpow_val]
  have hh : F (Multiplicative.ofAdd e) =
      ∏ c : SignedCopies t n, if 0 ≤ n c.1.val then
        F (Multiplicative.ofAdd (a c.1.val)) else
        (F (Multiplicative.ofAdd (a c.1.val)))⁻¹ := by
    rw [signedCopies_prod t n (fun b => F (Multiplicative.ofAdd (a b))), he, ofAdd_sum, map_prod]
    apply Finset.prod_congr rfl
    intro b _
    rw [ofAdd_zsmul, map_zpow]
  have hh' := congrArg (fun z : ℂˣ => (z : ℂ)) hh
  simpa only [hv, Units.coe_prod, Units.val_inv_eq_inv_val, apply_ite] using hh'

end HodgeLean.Foundations
