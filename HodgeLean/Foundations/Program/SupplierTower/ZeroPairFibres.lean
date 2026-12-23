module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.RiemannSurfaceQuotientDefs
public import HodgeLean.Foundations.Program.SchoenTowerGeometryDefs
public import HodgeLean.Foundations.Program.SchoenPowerComplexPoints
public import HodgeLean.Foundations.Program.SchoenCycleC1BranchSupportHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC1TupleHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC1DeckHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC1OrbitAssemblyHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC1EtalePullbackHelpers
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCoordinateActionLaws
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCycleC1ActionHelpers
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCycleC1InitialFreeHelpers
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCycleC1InitialOrbitHelpers
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerResidualPowers

@[expose] public section


/-! # Supplier-chart retype of `G32Native.ZeroPairFibres`
Group-generic copy, over `S : SupplierChartData G`, of `g32n_zeroPairFibres` from
`HodgeLean.Foundations.Program.G32Native.ZeroPairFibres`, which is stated over `g32p_Supplier`. The proof is the
original with the supplier retyped; the original is unchanged.
Native consumer of the original: SchoenTransferJ2NativeInput.lean:413–424 (U03–U04).
Finite cover descent and zero-pair étaleness remain explicit inputs.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- The zero-pair quotient has free exhaustive residual fibres.
Source: Schoen (1988), §1, p. 5, the residual cyclic action. -/
theorem g32n_zeroPairFibres
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z W B : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsIntegral W.left] [IsProjective W.hom]
    [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (p : Y ⟶ Z) (hp : ∀ u, a u ≫ p = p)
    (hpsurj : Function.Surjective (Point.map p))
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p x = Point.map p y ↔
      ∃ u, Point.map (a u) x = y)
    (C : Type) [TopologicalSpace C] [MulAction G C]
    (eY : rsq_Quot S.χ.ker C ≃ₜ ComplexPoint Y)
    (hpointAction : ∀ u z, Point.map (a u) (eY z) = eY (u • z))
    (r : ℕ) (σ : Fin (2 * r) ≃ Fin (supplier_chart_exponents S).length)
    (y : Fin (supplier_chart_exponents S).length → rsq_Quot S.χ.ker C)
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ i, Point.map p (eY z) = Point.map p (eY (y i)))
    (hr : r = 0)
    (h : ℕ) (hh : 0 < h + 1)
    (q : g3_power Y (h + 1) ⟶ W) [IsFinite q.left]
    (hqsurj : Function.Surjective (Point.map q))
    (hqinv : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
      ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ q = q)
    (hq : ∀ (A : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ A),
      (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
        ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ f = f) →
      ∃! u : W ⟶ A, q ≫ u = f)
    (γ : g3_power Z (h + 1) ⟶ B) [IsFinite γ.left]
    (hγsurj : Function.Surjective (Point.map γ))
    (hγinv : ∀ τ, s2_permute Z (h + 1) τ ≫ γ = γ)
    (hγ : ∀ (A : Over (Spec ↧ℂ)) (f : g3_power Z (h + 1) ⟶ A),
      (∀ τ, s2_permute Z (h + 1) τ ≫ f = f) → ∃! u : B ⟶ A, γ ≫ u = f)
    (β : W ⟶ B) (hβ : q ≫ β = s2_powerMap p (h + 1) ≫ γ)
    (d : W ⟶ W) (hd : d ≫ β = β)
    (hgenerator : q ≫ d = supplierChart_s2_action S Y a e (h + 1) (supplierChart_s2_delta S (h + 1) hh 1) 1 ≫ q)
    (b : ComplexPoint B) :
    End.of d ^ S.m = 1 ∧
    ∃ z : ComplexPoint W, Point.map β z = b ∧
      Function.Injective (fun t : Fin S.m => Point.map (End.of d ^ t.val).asHom z) ∧
      (∀ w : ComplexPoint W, Point.map β w = b →
        ∃ t : Fin S.m, Point.map (End.of d ^ t.val).asHom z = w) := by
  have hlength : (supplier_chart_exponents S).length = 0 := by
    have hc := Fintype.card_congr σ
    simp only [Fintype.card_fin, hr, Nat.mul_zero] at hc
    exact hc.symm
  let marks (i : Fin (supplier_chart_exponents S).length) := Point.map p (eY (y i))
  have hb (i : Fin (supplier_chart_exponents S).length) :
      b.underlying ∉ (s2c_branchIdeal Z B h γ (marks i)).support := by
    have := i.isLt
    omega
  have horder : End.of d ^ S.m = 1 := by
    have hpw := s2v_l1b_residual_generator_powers S Y W a e ha1 hamul
      (h + 1) hh q d hgenerator S.m
    have hz : supplierChart_s2_delta S (h + 1) hh (S.m : ZMod S.m) = 0 := by
      funext j
      simp only [ZMod.natCast_self, supplierChart_s2_delta, ite_self, Pi.zero_apply]
    rw [hz, (s2_coordinateAction_laws S Y a e ha1 hamul (h + 1)).1,
      Category.id_comp] at hpw
    obtain ⟨u, hu, huniq⟩ := hq W q hqinv
    apply End.ext
    exact (huniq _ hpw).trans (huniq (𝟙 W) (Category.comp_id q)).symm
  obtain ⟨v, hv⟩ := hγsurj b
  obtain ⟨x, hx⟩ := s2_powerMap_point_surjective p hpsurj (h + 1) v
  let z := Point.map q x
  have hz : Point.map β z = b := by
    change (x ≫ q) ≫ β = b
    rw [Category.assoc, hβ, ← Category.assoc]
    change Point.map γ (Point.map (s2_powerMap p (h + 1)) x) = b
    rw [hx, hv]
  have hfree (j : Fin (h + 1)) : Function.Injective (fun u =>
      Point.map (a u) (Point.map (g3_proj Y (h + 1) j) x)) := by
    let y := Point.map (g3_proj Y (h + 1) j) x
    have hav (i : Fin (supplier_chart_exponents S).length) : Point.map p y ≠ marks i := by
      intro hi
      apply hb i
      have hcoord : Point.map (g3_proj Z (h + 1) j) v = marks i := by
        have hc := s2_powerComplexPointEquiv_powerMap p (h + 1) x j
        change Point.map (g3_proj Z (h + 1) j) (Point.map (s2_powerMap p (h + 1)) x) = Point.map p y at hc
        rw [hx] at hc
        exact hc.trans hi
      have hm := s2e_c1_marked_coordinate_mem_branch_support Z B h γ hγinv (marks i) v j hcoord
      have hval : γ.left v.underlying = b.underlying := by
        simpa only [Point.underlying_map] using congrArg Point.underlying hv
      exact hval ▸ hm
    have ht := s2e_c1_curve_orbit_injective_off_marks S Y Z a p (rsq_Quot S.χ.ker C) (Fin (supplier_chart_exponents S).length) eY.toEquiv hpointAction
      marks hbranch (eY.symm y) (by
        change ∀ i, Point.map p (eY (eY.symm y)) ≠ marks i
        rw [eY.apply_symm_apply]
        exact hav)
    change Function.Injective (fun u => Point.map (a u) (eY (eY.symm y))) at ht
    rw [eY.apply_symm_apply] at ht
    exact ht
  have hperiod : Function.IsPeriodicPt (Point.map d) S.m z := by
    change (Point.map d)^[S.m] z = z
    rw [s2e_c1_point_map_power, horder]
    rfl
  have hreturn (n : ℕ) (hn : n < S.m) (hnz : (Point.map d)^[n] z = z) : n = 0 :=
    s2e_c1_initial_fixed_iterate_zero S Y Z W a e ha1 hamul p hp hporbit
      (h + 1) hh q hqsurj hqinv hq d hgenerator x hfree n hn hnz
  have hi : Function.Injective (fun t : Fin S.m => Point.map (End.of d ^ t.val).asHom z) := by
    simpa only [s2e_c1_point_map_power] using
      s2e_c1_periodic_orbit_injective (Point.map d) z S.m (NeZero.pos S.m) hperiod hreturn
  have he : ∀ w : ComplexPoint W, Point.map β w = Point.map β z →
      ∃ t : Fin S.m, Point.map (End.of d ^ t.val).asHom z = w := by
    intro w hw
    obtain ⟨t, ht⟩ := s2e_c1_initial_fibre_exhaustion S Y Z W B a e ha1 hamul p hporbit
      (h + 1) hh q hqsurj hqinv γ hγsurj hγinv hγ β hβ d hgenerator z w hw.symm
    exact ⟨t, (s2e_c1_point_map_power d t.val z).symm.trans ht⟩
  exact ⟨horder, z, hz, hi, fun w hw => he w (hw.trans hz.symm)⟩

end HodgeLean.Foundations.Program.SupplierTower
