module

public import HodgeLean.Foundations.Library.Representation.SupplierSimpleEndomorphisms

/-! Finite averaging of endomorphisms along a group action. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Summing all conjugates of an endomorphism gives an operator commuting with the action.
Source: Serre, Linear Representations of Finite Groups, §2.2, averaging argument. -/
theorem supplier_sum_conjugates_commute {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (f : Module.End k V) (h : G) :
    Commute (∑ g : G, ρ g * f * ρ (g⁻¹)) (ρ h) := by
  classical
  change (∑ g : G, ρ g * f * ρ (g⁻¹)) * ρ h =
    ρ h * (∑ g : G, ρ g * f * ρ (g⁻¹))
  rw [Finset.sum_mul, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => ρ g * f * ρ (g⁻¹) * ρ h)]
  apply Finset.sum_congr rfl
  intro g _
  change ρ (h * g) * f * ρ ((h * g)⁻¹) * ρ h = ρ h * (ρ g * f * ρ g⁻¹)
  simp only [mul_inv_rev, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  rw [map_mul, mul_assoc]

end HodgeLean.Foundations.Program.G34Native
