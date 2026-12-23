module

public import HodgeLean.Foundations.Library.Representation.SupplierNonscalarNormalAction
public import HodgeLean.Foundations.Library.Representation.SupplierNonscalarInertia

/-! Dimension descent for simple nilpotent group representations. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- Every simple nilpotent group representation of dimension other than one supplies a
 proper simple inertia representation of strictly smaller dimension.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_nilpotent_inertia_descent {k G : Type*} [Field k] [IsAlgClosed k]
    [Group G] [Group.IsNilpotent G] (V : FDRep k G) [Simple V]
    (hd : Module.finrank k V ≠ 1) :
    ∃ (A : Subgroup G) (hA : A.Normal),
      letI : A.Normal := hA
      ∃ χ : A →* kˣ, supplierWeightSpace V.ρ A χ ≠ ⊥ ∧
        supplierWeightStabilizer A χ ≠ ⊤ ∧ Simple (supplierInertiaFDRep V A χ) ∧
        Module.finrank k (supplierInertiaFDRep V A χ) < Module.finrank k V := by
  obtain ⟨A, hA, hc, hns⟩ := supplier_nilpotent_nonscalar_normal_action V hd
  letI : A.Normal := hA
  exact ⟨A, hA, supplier_proper_simple_inertia_of_action V A hc hns⟩

end HodgeLean.Foundations.Program.G34Native
