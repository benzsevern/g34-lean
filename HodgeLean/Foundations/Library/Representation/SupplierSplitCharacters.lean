module

public import HodgeLean.Foundations.Library.Representation.SupplierDeterminant

@[expose] public section

/-! Faithful evaluation of the integral/mod-two lattice on the split determinant torus. -/

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

variable {I K : Type*} [Fintype I] [Fintype K]

/-- Evaluate a lattice vector on independent nonzero determinant and sign coordinates.
Source: G34 v1.5, §4.2, X*(T) = Z^pairs ⊕ (Z/2)^quat. -/
def supplierSplitValue (a : (I → ℤ) × (K → ZMod 2))
    (t : I → ℂˣ) (s : K → rootsOfUnity 2 ℂ) : ℂˣ :=
  (∏ i, t i ^ a.1 i) * ∏ j, (s j : ℂˣ) ^ (a.2 j).val

private theorem sign_power_add (z : rootsOfUnity 2 ℂ) (a b : ZMod 2) :
    (z : ℂˣ) ^ (a + b).val = (z : ℂˣ) ^ a.val * (z : ℂˣ) ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ ((mem_rootsOfUnity 2 (z : ℂˣ)).mp z.property)).symm

/-- Addition in the full lattice evaluates as multiplication, including the mod-two part.
Source: G34 v1.5, §4.2, the character group law. -/
theorem supplier_split_value_add (a b : (I → ℤ) × (K → ZMod 2))
    (t : I → ℂˣ) (s : K → rootsOfUnity 2 ℂ) :
    supplierSplitValue (a + b) t s = supplierSplitValue a t s * supplierSplitValue b t s := by
  simp only [supplierSplitValue, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    zpow_add, sign_power_add, Finset.prod_mul_distrib]
  ac_rfl

/-- Distinct lattice vectors give different functions on the split determinant torus.
Source: G34 v1.5, §4.2, independent determinant and sign characters. -/
theorem supplier_split_value_injective :
    Function.Injective (fun a : (I → ℤ) × (K → ZMod 2) => supplierSplitValue a) := by
  classical
  intro a b hab
  apply Prod.ext
  · funext i
    let two : ℂˣ := Units.mk0 2 (by norm_num)
    let t : I → ℂˣ := fun j => if j = i then two else 1
    have hv := congrFun (congrFun hab t) (fun _ => 1)
    have hv' : two ^ a.1 i = two ^ b.1 i := by
      simpa [supplierSplitValue, t, apply_ite] using hv
    have hn := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) hv'
    have hn' : (2 : ℝ) ^ a.1 i = 2 ^ b.1 i := by
      simpa [two, norm_zpow] using hn
    exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hn'
  · funext j
    let minus : rootsOfUnity 2 ℂ := ⟨-1, by simp [mem_rootsOfUnity]⟩
    let s : K → rootsOfUnity 2 ℂ := fun k => if k = j then minus else 1
    have hv := congrFun (congrFun hab (fun _ => 1)) s
    have hv' : (-1 : ℂ) ^ (a.2 j).val = (-1 : ℂ) ^ (b.2 j).val := by
      have hc := congrArg (fun u : ℂˣ => (u : ℂ)) hv
      simpa [supplierSplitValue, s, minus, apply_ite] using hc
    apply ZMod.val_injective
    have ha := ZMod.val_lt (a.2 j)
    have hb := ZMod.val_lt (b.2 j)
    by_contra hn
    have hcases : ((a.2 j).val = 0 ∧ (b.2 j).val = 1) ∨
        ((a.2 j).val = 1 ∧ (b.2 j).val = 0) := by omega
    rcases hcases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> norm_num [h₁, h₂] at hv'

#print axioms supplier_split_value_add
#print axioms supplier_split_value_injective

end HodgeLean.Foundations.Program.G34Native
