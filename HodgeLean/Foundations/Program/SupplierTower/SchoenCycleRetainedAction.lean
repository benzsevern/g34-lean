module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SchoenCycleRetainedAction
public import HodgeLean.Foundations.Program.SupplierChartDefs

/-! # Supplier-chart retype of `SchoenCycleRetainedAction`
Group-generic copies, over `S : SupplierChartData G`, of the declarations of
`HodgeLean.Foundations.Program.SchoenCycleRetainedAction` that are stated over `g32p_Supplier`. The proofs are the
originals with the supplier retyped; the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- Identity and composition for the specified coordinate action.
Source: Schoen (1988), section 1, printed pp. 5–6. -/
theorem s2e_retained_coordinate_laws {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ) :
    supplierChart_s2_action S Y a e h 0 1 = 𝟙 (g3_power Y h) ∧
    ∀ (v w : Fin h → ZMod S.m) (σ τ : Equiv.Perm (Fin h)),
      supplierChart_s2_action S Y a e h v σ ≫ supplierChart_s2_action S Y a e h w τ =
        supplierChart_s2_action S Y a e h (fun i => w i + v (τ.symm i)) (τ * σ) := by
  have hc (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)) (i : Fin h) :
      supplierChart_s2_action S Y a e h v σ ≫ g3_proj Y h i =
        g3_proj Y h (σ.symm i) ≫ a (e.symm (.ofAdd (v i))) := s2_check_lift_proj _ _ _
  constructor
  · apply s2e_power_hom_ext h
    intro i
    rw [hc]
    simp only [Pi.zero_apply, ofAdd_zero, map_one, ha1,
      Category.comp_id, Category.id_comp]
    rfl
  · intro v w σ τ
    apply s2e_power_hom_ext h
    intro i
    rw [Category.assoc, hc, ← Category.assoc, hc, Category.assoc, hc]
    rw [ofAdd_add, map_mul, hamul]
    rfl

/-- Realize each retained element by the specified scheme automorphism.
Source: Schoen (1988), section 1, printed pp. 5–6. -/
def s2e_retainedAction {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m)) (h : ℕ)
    (g : s2e_Retained S.m h) : g3_power Y h ⟶ g3_power Y h :=
  supplierChart_s2_action S Y a e h g.vector g.perm

/-- The realization has the action order used by rational quotient comparison.
Source: Schoen (1988), section 1, printed pp. 5–6. -/
theorem s2e_retainedAction_laws {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ) :
    s2e_retainedAction S Y a e h 1 = 𝟙 _ ∧
    ∀ u v, s2e_retainedAction S Y a e h (u * v) =
      s2e_retainedAction S Y a e h v ≫ s2e_retainedAction S Y a e h u := by
  obtain ⟨h1, hmul⟩ := s2e_retained_coordinate_laws S Y a e ha1 hamul h
  exact ⟨h1, fun u v => (hmul v.vector u.vector v.perm u.perm).symm⟩

end HodgeLean.Foundations.Program.SupplierTower
