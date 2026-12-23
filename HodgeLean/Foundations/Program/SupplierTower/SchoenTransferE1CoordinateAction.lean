module

public import HodgeLean.Foundations.Program.SchoenTransferE1Defs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTransferE1CoordinateAction

@[expose] public section

/-! # Supplier-chart retype of `SchoenTransferE1CoordinateAction`
Group-generic copies, over `S : SupplierChartData G`, of `s4_e1_action_projection`, `s4_e1_deck_action_zero`,
`s4_e1_deck_action_add` from `HodgeLean.Foundations.Program.SchoenTransferE1CoordinateAction`, which are stated over
`g32p_Supplier`. The proofs are the originals with the supplier retyped; the originals are unchanged.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- The actual deck-permutation map has its specified coordinate square.
Source: Schoen (1988), §1, p. 5, and §2, p. 12. -/
theorem s4_e1_action_projection
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (h : ℕ) (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)) (i : Fin h) :
    supplierChart_s2_action S Y a e h v σ ≫ g3_proj Y h i =
      g3_proj Y h (σ.symm i) ≫ a (e.symm (.ofAdd (v i))) :=
  s4_e1_power_lift_projection h _ i

/-- The zero deck tuple gives the identity on the actual scheme power.
Source: Schoen (1988), §1, p. 5, the deck group action. -/
theorem s4_e1_deck_action_zero
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (h : ℕ) :
    supplierChart_s2_action S Y a e h 0 1 = 𝟙 (g3_power Y h) := by
  apply s4_e1_power_hom_ext
  intro i
  have he := SupplierTower.s4_e1_action_projection S Y a e h 0 1 i
  change supplierChart_s2_action S Y a e h 0 1 ≫ g3_proj Y h i =
    g3_proj Y h i ≫ a (e.symm (.ofAdd 0)) at he
  rw [ofAdd_zero, map_one, ha1, Category.comp_id] at he
  exact he.trans (Category.id_comp (g3_proj Y h i)).symm

/-- Actual coordinate deck maps compose by addition of their tuples.
Source: Schoen (1988), §1, p. 5, the deck group action. -/
theorem s4_e1_deck_action_add
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (hamul : ∀ u v, a (u * v) = a u ≫ a v)
    (h : ℕ) (v w : Fin h → ZMod S.m) :
    supplierChart_s2_action S Y a e h v 1 ≫ supplierChart_s2_action S Y a e h w 1 =
      supplierChart_s2_action S Y a e h (v + w) 1 := by
  apply s4_e1_power_hom_ext
  intro i
  have hv := SupplierTower.s4_e1_action_projection S Y a e h v 1 i
  have hw := SupplierTower.s4_e1_action_projection S Y a e h w 1 i
  have ht := SupplierTower.s4_e1_action_projection S Y a e h (v + w) 1 i
  change supplierChart_s2_action S Y a e h v 1 ≫ g3_proj Y h i =
    g3_proj Y h i ≫ a (e.symm (.ofAdd (v i))) at hv
  change supplierChart_s2_action S Y a e h w 1 ≫ g3_proj Y h i =
    g3_proj Y h i ≫ a (e.symm (.ofAdd (w i))) at hw
  change supplierChart_s2_action S Y a e h (v + w) 1 ≫ g3_proj Y h i =
    g3_proj Y h i ≫ a (e.symm (.ofAdd (v i + w i))) at ht
  calc
    (supplierChart_s2_action S Y a e h v 1 ≫ supplierChart_s2_action S Y a e h w 1) ≫ g3_proj Y h i =
        (supplierChart_s2_action S Y a e h v 1 ≫ g3_proj Y h i) ≫ a (e.symm (.ofAdd (w i))) := by
          rw [Category.assoc, hw, ← Category.assoc]
    _ = (g3_proj Y h i ≫ a (e.symm (.ofAdd (v i)))) ≫ a (e.symm (.ofAdd (w i))) := by rw [hv]
    _ = g3_proj Y h i ≫ a (e.symm (.ofAdd (v i + w i))) := by
      rw [Category.assoc, ← hamul, ← map_mul]
      rfl
    _ = supplierChart_s2_action S Y a e h (v + w) 1 ≫ g3_proj Y h i := ht.symm

#print axioms SupplierTower.s4_e1_action_projection
#print axioms SupplierTower.s4_e1_deck_action_zero
#print axioms SupplierTower.s4_e1_deck_action_add

end HodgeLean.Foundations.Program.SupplierTower
