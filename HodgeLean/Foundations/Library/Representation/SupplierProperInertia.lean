module

public import HodgeLean.Foundations.Library.Representation.SupplierInertiaRepresentation
public import HodgeLean.Foundations.Library.Representation.SupplierWeightInertia

/-! Proper simple inertia representations in faithful actions. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- A noncentral commutative normal subgroup in a faithful simple action supplies
 a nonzero weight and a simple representation of its proper inertia subgroup.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_proper_simple_inertia {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    (V : FDRep k G) [Simple V] (hfaith : Function.Injective V.ρ)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] (hna : ¬ A ≤ Subgroup.center G) :
    ∃ χ : A →* kˣ, supplierWeightSpace V.ρ A χ ≠ ⊥ ∧
      supplierWeightStabilizer A χ ≠ ⊤ ∧ Simple (supplierInertiaFDRep V A χ) := by
  obtain ⟨χ, hn, _⟩ := supplier_simple_weight_orbit V A
  obtain ⟨g, hg⟩ := supplier_noncentral_weight_moves V hfaith A χ hn hna
  exact ⟨χ, hn, supplier_weightStabilizer_ne_top A χ g hg, supplier_inertia_simple V A χ hn⟩

end HodgeLean.Foundations.Program.G34Native
