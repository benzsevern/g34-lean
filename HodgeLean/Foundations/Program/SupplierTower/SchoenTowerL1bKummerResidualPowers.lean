module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCoordinateActionLaws

/-! # Supplier-chart retype of `SchoenTowerL1bKummerResidualPowers`
Group-generic copy, over `S : SupplierChartData G`, of `s2v_l1b_residual_generator_powers` from
`HodgeLean.Foundations.Program.SchoenTowerL1bKummerResidualPowers`, which is stated over `g32p_Supplier`.
The proof is the original with the supplier retyped; the original is
unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- Powers of the retained residual generator lift to the corresponding first-coordinate translations.
Source: Schoen (1988), §1, p. 5, the residual cyclic action. -/
theorem s2v_l1b_residual_generator_powers
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) (hn : 0 < n) (q : g3_power Y n ⟶ W) (d : W ⟶ W)
    (hgen : q ≫ d = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1 ≫ q)
    (k : ℕ) :
    q ≫ (End.of d ^ k).asHom =
      supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn (k : ZMod S.m)) 1 ≫ q := by
  induction k with
  | zero =>
    have hz : supplierChart_s2_delta S n hn (0 : ZMod S.m) = 0 := by
      funext j
      simp only [supplierChart_s2_delta, ite_self, Pi.zero_apply]
    rw [Nat.cast_zero, hz, (s2_coordinateAction_laws S Y a e ha1 hamul n).1]
    simp only [pow_zero, End.one_def, Category.comp_id, Category.id_comp]
  | succ k ih =>
    rw [pow_succ, End.mul_asHom]
    change q ≫ (d ≫ (End.of d ^ k).asHom) = _
    rw [← Category.assoc, hgen, Category.assoc, ih, ← Category.assoc,
      (s2_coordinateAction_laws S Y a e ha1 hamul n).2]
    have he : (fun j => supplierChart_s2_delta S n hn (k : ZMod S.m) j +
        supplierChart_s2_delta S n hn 1 ((1 : Equiv.Perm (Fin n)).symm j)) =
        supplierChart_s2_delta S n hn ((k + 1 : ℕ) : ZMod S.m) := by
      funext j
      simp only [Equiv.Perm.one_symm, Equiv.Perm.one_apply]
      by_cases hj : j = ⟨0, hn⟩
      · simp only [supplierChart_s2_delta, hj, ite_true, Nat.cast_add, Nat.cast_one]
      · simp only [supplierChart_s2_delta, hj, ite_false, add_zero]
    rw [he, one_mul]

end HodgeLean.Foundations.Program.SupplierTower
