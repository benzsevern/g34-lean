module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCoordinateActionLaws
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCycleGeometryChecks

/-! # Supplier-chart retype of three I1b translation lemmas (L4b unit B2)
Group-generic copies, over `S : SupplierChartData G`, of `s2v_single_coordinate_translation_fixed`,
`s2v_quotient_translation_same_sum` and `s2v_curve_inertia_on_entire_fibre` from
`HodgeLean.Foundations.Program.SchoenTowerI1bTranslations`. The proofs are the originals with the
supplier retyped; the originals are unchanged.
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

/-- A translation supported in one fixed coordinate fixes the actual product point.
Source: the universal property of the iterated scheme product. -/
theorem s2v_single_coordinate_translation_fixed
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (h : ℕ) (j : Fin h) (t : ZMod S.m)
    (x : ComplexPoint (g3_power Y h))
    (hx : Point.map (a (e.symm (.ofAdd t))) (Point.map (g3_proj Y h j) x) =
      Point.map (g3_proj Y h j) x) :
    Point.map (supplierChart_s2_action S Y a e h (Pi.single j t) 1) x = x := by
  classical
  obtain ⟨hlim⟩ := spec_g3_isLimit_fan_aux Y h
  apply Fan.IsLimit.hom_ext hlim
  intro i
  change (x ≫ supplierChart_s2_action S Y a e h (Pi.single j t) 1) ≫ g3_proj Y h i =
    x ≫ g3_proj Y h i
  rw [Category.assoc, supplierChart_s2_action, s2_check_lift_proj]
  have hi : (1 : Equiv.Perm (Fin h)).symm i = i := rfl
  rw [hi]
  by_cases hij : i = j
  · subst i
    simpa only [Point.map, Category.assoc, Pi.single_eq_same] using hx
  · simp [Pi.single_eq_of_ne hij, ha1]

/-- Translation vectors with equal sums induce the same map to the retained quotient.
Source: Schoen (1988), §1, p. 5, the sum kernel. -/
theorem s2v_quotient_translation_same_sum
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (h : ℕ) (q : g3_power Y h ⟶ W)
    (hqinv : ∀ (v : Fin h → ZMod S.m), ∑ i, v i = 0 →
      supplierChart_s2_action S Y a e h v 1 ≫ q = q)
    (v w : Fin h → ZMod S.m) (hvw : ∑ i, v i = ∑ i, w i) :
    supplierChart_s2_action S Y a e h v 1 ≫ q = supplierChart_s2_action S Y a e h w 1 ≫ q := by
  have hz : ∑ i, (v i - w i) = 0 := by rw [Finset.sum_sub_distrib, hvw, sub_self]
  have hc := (s2_coordinateAction_laws S Y a e ha1 hamul h).2 w (fun i => v i - w i) 1 1
  have hid : (fun i => v i - w i + w ((1 : Equiv.Perm (Fin h)).symm i)) = v := by
    funext i
    change v i - w i + w i = v i
    exact sub_add_cancel _ _
  rw [hid, one_mul] at hc
  rw [← hc, Category.assoc, hqinv _ hz]

/-- A stabilizer of one point fixes its entire fibre in a cyclic curve quotient.
Source: Schoen (1988), §1, cyclic stabilizers and quotient fibres. -/
theorem s2v_curve_inertia_on_entire_fibre
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (p : Y ⟶ Z)
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p x = Point.map p y ↔
      ∃ u, Point.map (a u) x = y)
    (u : S.H ⧸ S.χ.ker) (y : ComplexPoint Y)
    (hy : Point.map (a u) y = y) (x : ComplexPoint Y)
    (hx : Point.map p x = Point.map p y) : Point.map (a u) x = x := by
  obtain ⟨v, rfl⟩ := (hporbit y x).mp hx.symm
  have huv : u * v = v * u := by
    apply e.injective
    simp only [map_mul, mul_comm]
  change (y ≫ a v) ≫ a u = y ≫ a v
  rw [Category.assoc, ← hamul, huv, hamul, ← Category.assoc]
  exact congrArg (fun z : ComplexPoint Y => z ≫ a v) hy

end HodgeLean.Foundations.Program.SupplierTower
