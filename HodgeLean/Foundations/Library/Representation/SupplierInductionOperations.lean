module

public import HodgeLean.Papers.PapersSupplyDefs

/-! Operations on the induced functions used in integral character induction. -/

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers

variable {k G : Type*} [Field k] [Group G] [Fintype G]
variable (H : Subgroup G) [Fintype H]

/-- Induction of functions is linear, with the subgroup-order normalization retained.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12. -/
def supplierInductionLinear : (H → k) →ₗ[k] (G → k) where
  toFun := papersIndCF H
  map_add' f f' := by
    classical
    funext g
    simp only [papersIndCF, Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp
  map_smul' c f := by
    classical
    funext g
    simp only [papersIndCF, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm c]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp

/-- Multiplication by a class function commutes with induction after restriction.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12 (induced character formula). -/
theorem supplier_induction_projection (f : G → k)
    (hf : ∀ g x, f (x * g * x⁻¹) = f g) (ψ : H → k) (g : G) :
    papersIndCF H (fun h => f h * ψ h) g = f g * papersIndCF H ψ g := by
  classical
  unfold papersIndCF
  rw [mul_left_comm (f g)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp only [hf, mul_zero]

/-- The value at the identity retains both group orders.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12. -/
theorem supplier_induction_one (ψ : H → k) :
    papersIndCF H ψ 1 = (Fintype.card H : k)⁻¹ * (Fintype.card G : k) * ψ 1 := by
  classical
  unfold papersIndCF
  simp only [mul_one, mul_inv_cancel]
  have hs : (∑ _ : G, if h : (1 : G) ∈ H then ψ ⟨1, h⟩ else 0) =
      (Fintype.card G : k) * ψ 1 := by
    simp only [dif_pos H.one_mem]
    change (∑ _ : G, ψ 1) = _
    simp
  rw [hs, mul_assoc]

/-- An integral induction identity for the constant function acts on every class function.
Source: Serre, Linear Representations of Finite Groups, §10.5, proof of Theorem 20
(the projection-formula reduction). -/
theorem supplier_induction_from_unit {ι : Type*} [Fintype ι]
    (Hs : ι → Subgroup G) [∀ i, Fintype (Hs i)]
    (ψ : (i : ι) → Hs i → k) (n : ι → ℤ)
    (hunit : ∀ g, (1 : k) = ∑ i, (n i : k) * papersIndCF (Hs i) (ψ i) g)
    (f : G → k) (hf : ∀ g x, f (x * g * x⁻¹) = f g) (g : G) :
    f g = ∑ i, (n i : k) * papersIndCF (Hs i) (fun h => f h * ψ i h) g := by
  calc
    f g = f g * 1 := (mul_one _).symm
    _ = f g * ∑ i, (n i : k) * papersIndCF (Hs i) (ψ i) g := by rw [← hunit]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [supplier_induction_projection (Hs i) f hf]
      ring

end HodgeLean.Foundations.Program.G34Native
