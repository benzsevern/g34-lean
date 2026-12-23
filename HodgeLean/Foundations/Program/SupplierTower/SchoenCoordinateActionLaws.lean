module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SchoenCoordinateActionLaws
public import HodgeLean.Foundations.Program.SupplierChartDefs

/-! # Supplier-chart retype of `SchoenCoordinateActionLaws`
Group-generic copies, over `S : SupplierChartData G`, of the declarations of
`HodgeLean.Foundations.Program.SchoenCoordinateActionLaws` that are stated over `g32p_Supplier`. The proofs are the
originals with the supplier retyped; the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- The retained coordinate actions have their actual identity and composition laws independently of the target geometry proofs. -/
theorem s2_coordinateAction_laws {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ) :
    supplierChart_s2_action S Y a e h 0 1 = 𝟙 (g3_power Y h) ∧
    ∀ (v w : Fin h → ZMod S.m) (σ τ : Equiv.Perm (Fin h)),
      supplierChart_s2_action S Y a e h v σ ≫ supplierChart_s2_action S Y a e h w τ =
        supplierChart_s2_action S Y a e h (fun i => w i + v (τ.symm i)) (τ * σ) := by
  constructor
  · apply s2_product_hom_ext h
    intro i
    simp only [supplierChart_s2_action, s2_check_lift_proj, Equiv.Perm.one_apply,
      Equiv.Perm.one_symm, Pi.zero_apply, ofAdd_zero, map_one,
      ha1, Category.comp_id, Category.id_comp]
  · intro v w σ τ
    apply s2_product_hom_ext h
    intro i
    simp only [supplierChart_s2_action, Category.assoc, s2_check_lift_proj]
    rw [← Category.assoc, s2_check_lift_proj, Category.assoc, ← hamul]
    congr 1
    exact congrArg a (map_mul e.symm _ _).symm

end HodgeLean.Foundations.Program.SupplierTower
