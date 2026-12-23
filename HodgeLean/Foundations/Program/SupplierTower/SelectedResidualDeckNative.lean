module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.HurwitzPrymDefs
public import HodgeLean.Foundations.Program.RiemannSurfaceQuotientDefs
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCoordinateActionLaws
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCycleGeometryChecks
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerI1bTranslations
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerI1bTranslationsL4b
public import HodgeLean.Foundations.Program.SupplierTower.SelectedInitialPairedEtale

/-! # Supplier-chart retype of the residual deck order and the residual iterate lemmas
Group-generic copies, over `S : SupplierChartData G`, of `g32w_translation_order`
(`G32Native/SelectedResidualDeckNative.lean`), `s2v_residual_iterate_fixed_of_coordinate` and
`s2v_rotation_exponent_fixes_curve_fibre` (`SchoenTowerI1bTranslations.lean`). The proofs are the
originals with the supplier retyped; the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- A descended coordinate translation has order dividing the retained modulus.
Generic retype of `HodgeLean.Foundations.Program.g32w_translation_order` over a supplier chart
`S : SupplierChartData G` of any finite group (L4b retype unit B4).
Source: Schoen (1988), §1, p. 5 (the translation δ on the quotient). -/
theorem g32w_translation_order {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) {W : Over (Spec ↧ℂ)} (q : g3_power Y n ⟶ W)
    (hqinv : ∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v τ ≫ q = q)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v τ ≫ f = f) →
      ∃! u : W ⟶ T, q ≫ u = f)
    (w : Fin n → ZMod S.m) (d : W ⟶ W)
    (hd : q ≫ d = supplierChart_s2_action S Y a e n w 1 ≫ q) :
    (End.of d ^ S.m).asHom = 𝟙 W := by
  apply SupplierTower.g32w_quotient_hom_ext S Y a e n q hqinv hq
  rw [SupplierTower.g32w_translation_power S Y a e ha1 hamul n q w d hd]
  have hz : S.m • w = 0 := by
    funext i
    change S.m • w i = 0
    rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod S.m) S.m, zero_mul]
  rw [hz, (SupplierTower.s2_coordinateAction_laws S Y a e ha1 hamul n).1,
    Category.id_comp, Category.comp_id]

/-- A fixed coordinate forces the corresponding residual deck iterate to fix its quotient point.
Generic retype of `HodgeLean.Foundations.Program.s2v_residual_iterate_fixed_of_coordinate` over a
supplier chart `S : SupplierChartData G` of any finite group (L4b retype unit B4).
Source: Schoen (1988), §1, p. 5, the sum-kernel quotient. -/
theorem s2v_residual_iterate_fixed_of_coordinate
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (h : ℕ) (hh : 0 < h) (q : g3_power Y h ⟶ W)
    (hqinv : ∀ (v : Fin h → ZMod S.m), ∑ i, v i = 0 →
      supplierChart_s2_action S Y a e h v 1 ≫ q = q)
    (d : W ⟶ W)
    (hgenerator : q ≫ d =
      supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh 1) 1 ≫ q)
    (n : ℕ) (j : Fin h) (x : ComplexPoint (g3_power Y h))
    (hx : Point.map (a (e.symm (.ofAdd (n : ZMod S.m))))
      (Point.map (g3_proj Y h j) x) = Point.map (g3_proj Y h j) x) :
    (Point.map d)^[n] (Point.map q x) = Point.map q x := by
  classical
  rw [SupplierTower.s2v_residual_generator_iterate S Y W a e ha1 hamul h hh q d hgenerator]
  have hs : ∑ i, supplierChart_s2_delta S h hh (n : ZMod S.m) i =
      ∑ i, Pi.single j (n : ZMod S.m) i := by
    rw [SupplierTower.s2_check_delta_sum]
    simp [Pi.single_apply]
  have he := SupplierTower.s2v_quotient_translation_same_sum S Y W a e ha1 hamul h q hqinv
    (supplierChart_s2_delta S h hh (n : ZMod S.m)) (Pi.single j (n : ZMod S.m)) hs
  calc
    Point.map q (Point.map (supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh n) 1) x) =
        Point.map q
          (Point.map (supplierChart_s2_action S Y a e h (Pi.single j (n : ZMod S.m)) 1) x) := by
      simpa only [Point.map, Category.assoc] using congrArg (fun f => x ≫ f) he
    _ = Point.map q x := congrArg (Point.map q)
      (SupplierTower.s2v_single_coordinate_translation_fixed S Y a e ha1 h j n x hx)

/-- The retained rotation exponent fixes every point over its branch value.
Generic retype of `HodgeLean.Foundations.Program.s2v_rotation_exponent_fixes_curve_fibre` over a
supplier chart `S : SupplierChartData G` of any finite group (L4b retype unit B4).
Source: Schoen (1988), §1, p. 5, inertia exponents of the cyclic curve cover. -/
theorem s2v_rotation_exponent_fixes_curve_fibre
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (p : Y ⟶ Z)
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p x = Point.map p y ↔
      ∃ u, Point.map (a u) x = y)
    (C : Type) [TopologicalSpace C] [MulAction G C]
    [ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
    (eY : rsq_Quot S.χ.ker C ≃ₜ ComplexPoint Y)
    (hpointAction : ∀ u y, Point.map (a u) (eY y) = eY (u • y))
    (y : rsq_Quot S.χ.ker C) (rot : S.H ⧸ S.χ.ker) (n : ℕ)
    (hrot : b4_IsRotGen ℂ y rot ∧ e rot = Multiplicative.ofAdd (n : ZMod S.m))
    (x : ComplexPoint Y) (hx : Point.map p x = Point.map p (eY y)) :
    Point.map (a (e.symm (.ofAdd (n : ZMod S.m)))) x = x := by
  have hy : Point.map (a rot) (eY y) = eY y := by
    rw [hpointAction, hrot.1.1]
  have he : e.symm (.ofAdd (n : ZMod S.m)) = rot := by
    rw [← hrot.2, e.symm_apply_apply]
  rw [he]
  exact SupplierTower.s2v_curve_inertia_on_entire_fibre S Y Z a e hamul p hporbit rot (eY y)
    hy x hx

end HodgeLean.Foundations.Program.SupplierTower
