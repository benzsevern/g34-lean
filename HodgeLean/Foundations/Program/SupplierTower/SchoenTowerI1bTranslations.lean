module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SchoenTowerI1bTranslations
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCoordinateActionLaws
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCycleGeometryChecks

/-! # Supplier-chart retype of `SchoenTowerI1bTranslations`
Group-generic copies, over `S : SupplierChartData G`, of the declarations of
`HodgeLean.Foundations.Program.SchoenTowerI1bTranslations` that are stated over `g32p_Supplier`. The proofs are the
originals with the supplier retyped; the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- Iterates of the retained residual generator are represented by delta translations.
Source: Schoen (1988), §1, p. 5, the residual cyclic action. -/
theorem s2v_residual_generator_iterate
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (h : ℕ) (hh : 0 < h) (q : g3_power Y h ⟶ W) (d : W ⟶ W)
    (hgenerator : q ≫ d = supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh 1) 1 ≫ q)
    (n : ℕ) (x : ComplexPoint (g3_power Y h)) :
    (Point.map d)^[n] (Point.map q x) =
      Point.map q (Point.map (supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh n) 1) x) := by
  classical
  obtain ⟨hz, hadd⟩ := s2_coordinateAction_laws S Y a e ha1 hamul h
  induction n with
  | zero =>
    have hzero : supplierChart_s2_delta S h hh (0 : ZMod S.m) = 0 := by
      funext i
      simp [supplierChart_s2_delta]
    simp only [Nat.cast_zero, hzero, hz, Function.iterate_zero, id_eq, Point.map,
      Category.comp_id]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change ((x ≫ supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh n) 1) ≫ q) ≫ d = _
    rw [Category.assoc, hgenerator, ← Category.assoc, Category.assoc x,
      hadd _ _ 1 1]
    have he : (fun i => supplierChart_s2_delta S h hh 1 i +
        supplierChart_s2_delta S h hh (n : ZMod S.m) ((1 : Equiv.Perm (Fin h)).symm i)) =
        supplierChart_s2_delta S h hh (n + 1) := by
      funext i
      change supplierChart_s2_delta S h hh 1 i + supplierChart_s2_delta S h hh (n : ZMod S.m) i = _
      simp only [supplierChart_s2_delta]
      split_ifs <;> simp [add_comm]
    rw [he, one_mul]
    simp only [Nat.cast_add, Nat.cast_one, Point.map]

/-- Any translation and permutation has the same quotient map as its delta sum. -/
theorem s2v_action_quotient_delta_sum
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (h : ℕ) (hh : 0 < h) (q : g3_power Y h ⟶ W)
    (hqinv : ∀ (v : Fin h → ZMod S.m) (τ : Equiv.Perm (Fin h)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e h v τ ≫ q = q)
    (v : Fin h → ZMod S.m) (τ : Equiv.Perm (Fin h)) :
    supplierChart_s2_action S Y a e h v τ ≫ q =
      supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh (∑ i, v i)) 1 ≫ q := by
  let δ := supplierChart_s2_delta S h hh (∑ i, v i)
  let w := fun i => v i - δ (τ.symm i)
  have hw : ∑ i, w i = 0 := by
    dsimp [w]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp τ.symm, s2_check_delta_sum, sub_self]
  have hc := (s2_coordinateAction_laws S Y a e ha1 hamul h).2 δ w 1 τ
  have he : (fun i => w i + δ (τ.symm i)) = v := by
    funext i
    exact sub_add_cancel _ _
  rw [he, mul_one] at hc
  rw [← hc, Category.assoc, hqinv w τ hw]

end HodgeLean.Foundations.Program.SupplierTower
