module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerResidualPowers
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerResidualOrder

/-! # Supplier-chart retype of the L1b Kummer full-orbit lemmas (L4b retype unit T5)
Group-generic copies, over `S : SupplierChartData G`, of `s2v_l1b_full_action_powerMap`
(`HodgeLean.Foundations.Program.SchoenTowerL1bKummerFullOrbits`), `s2v_l1b_residual_order_of_orbits`
(`HodgeLean.Foundations.Program.SchoenTowerL1bKummerResidualOrder`) and
`s2v_l1b_coordinate_action_descends_as_power` (`HodgeLean.Foundations.Program.SchoenTowerL1bKummerResidualPowers`),
which are stated over `g32p_Supplier`. The proofs are the originals with the supplier retyped; the originals are
unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- The coordinate translations disappear under the actual coordinatewise curve quotient.
Source: Schoen (1988), §1, p. 5, the coordinate action on the fibre power. -/
theorem s2v_l1b_full_action_powerMap
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (p : Y ⟶ Z) (hp : ∀ u, a u ≫ p = p) (n : ℕ)
    (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)) :
    supplierChart_s2_action S Y a e n v τ ≫ s2_powerMap p n =
      s2_powerMap p n ≫ s2_permute Z n τ := by
  apply s2_product_hom_ext n
  intro j
  simp only [Category.assoc, s2_powerMap, s2_permute, supplierChart_s2_action, s2_check_lift_proj]
  rw [← Category.assoc, s2_check_lift_proj, Category.assoc, hp]

/-- The residual generator has the full cyclic order, detected on a diagonal
of a rational point with injective orbit.
Source: Schoen (1988), §1, p. 5, the residual cyclic action. -/
theorem s2v_l1b_residual_order_of_orbits
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a) (n : ℕ) (hn : 0 < n)
    (q : g3_power Y n ⟶ W) [Epi q] (d : W ⟶ W)
    (hgen : q ≫ d = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1 ≫ q)
    (horbit : ∀ x y : ComplexPoint (g3_power Y n),
      Point.map q x = Point.map q y ↔
        ∃ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
          (∑ j, v j = 0) ∧ Point.map (supplierChart_s2_action S Y a e n v τ) x = y)
    (hm : 0 < S.m) : orderOf (End.of d) = S.m := by
  obtain ⟨z, hz⟩ := s2v_l1b_exists_injective_point_orbit Y _ a ha1 hamul hinj
  let t : ComplexPoint (g3_power Y n) := s2_lift n (fun _ => z)
  have hperiod (k : ℕ) (hk : End.of d ^ k = 1) : (k : ZMod S.m) = 0 := by
    have hqk := SupplierTower.s2v_l1b_residual_generator_powers S Y W a e ha1 hamul n hn q d hgen k
    rw [hk] at hqk
    have hqt : Point.map q t = Point.map q
        (Point.map (supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn (k : ZMod S.m)) 1) t) := by
      change t ≫ q = (t ≫ _) ≫ q
      rw [Category.assoc, ← hqk]
      rfl
    obtain ⟨v, τ, hv, hvt⟩ := (horbit _ _).mp hqt
    have he : v = supplierChart_s2_delta S n hn (k : ZMod S.m) := by
      funext j
      have hc := congrArg (fun p : ComplexPoint (g3_power Y n) => p ≫ g3_proj Y n j) hvt
      simp only [Point.map, Category.assoc, supplierChart_s2_action, s2_check_lift_proj] at hc
      change (t ≫ g3_proj Y n (τ.symm j)) ≫ _ =
        (t ≫ g3_proj Y n ((1 : Equiv.Perm (Fin n)).symm j)) ≫ _ at hc
      dsimp only [t] at hc
      rw [s2_check_lift_proj, s2_check_lift_proj] at hc
      have hu := hz hc
      simpa only [e.apply_symm_apply, toAdd_ofAdd] using congrArg (fun u => (e u).toAdd) hu
    rw [he] at hv
    simpa [supplierChart_s2_delta] using hv
  apply (orderOf_eq_iff hm).mpr
  constructor
  · apply End.ext
    apply (cancel_epi q).mp
    have hp := SupplierTower.s2v_l1b_residual_generator_powers S Y W a e ha1 hamul n hn q d hgen S.m
    have hd : supplierChart_s2_delta S n hn (S.m : ZMod S.m) = 0 := by
      funext j
      simp only [ZMod.natCast_self, supplierChart_s2_delta, ite_self, Pi.zero_apply]
    rw [hd, (SupplierTower.s2_coordinateAction_laws S Y a e ha1 hamul n).1,
      Category.id_comp] at hp
    exact hp.trans (Category.comp_id q).symm
  · intro k hkm hkpos hk
    have hdvd := (ZMod.natCast_eq_zero_iff k S.m).mp (hperiod k hk)
    exact (Nat.not_dvd_of_pos_of_lt hkpos hkm) hdvd

/-- Coordinate actions with a given translation sum induce that power of the retained residual generator.
Source: Schoen (1988), §1, p. 5, the residual cyclic action. -/
theorem s2v_l1b_coordinate_action_descends_as_power
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) (hn : 0 < n) (q : g3_power Y n ⟶ W) (d : W ⟶ W)
    (hinv : ∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
      ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v τ ≫ q = q)
    (hgen : q ≫ d = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1 ≫ q)
    (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n))
    (k : ℕ) (hk : (k : ZMod S.m) = ∑ j, v j) :
    supplierChart_s2_action S Y a e n v τ ≫ q = q ≫ (End.of d ^ k).asHom := by
  let w := fun j => v j - supplierChart_s2_delta S n hn (k : ZMod S.m) j
  have hw : ∑ j, w j = 0 := by
    dsimp only [w]
    rw [Finset.sum_sub_distrib]
    have hd : ∑ j, supplierChart_s2_delta S n hn (k : ZMod S.m) j = (k : ZMod S.m) := by
      simp [supplierChart_s2_delta]
    rw [hd, hk, sub_self]
  have he : (fun j => supplierChart_s2_delta S n hn (k : ZMod S.m) j +
      w ((1 : Equiv.Perm (Fin n)).symm j)) = v := by
    funext j
    simp only [Equiv.Perm.one_symm, Equiv.Perm.one_apply, w, add_sub_cancel]
  have hcomp : supplierChart_s2_action S Y a e n w τ ≫
      supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn (k : ZMod S.m)) 1 =
      supplierChart_s2_action S Y a e n v τ := by
    rw [(SupplierTower.s2_coordinateAction_laws S Y a e ha1 hamul n).2, he, one_mul]
  rw [← hcomp, Category.assoc,
    ← SupplierTower.s2v_l1b_residual_generator_powers S Y W a e ha1 hamul n hn q d hgen,
    ← Category.assoc, hinv w τ hw]

end HodgeLean.Foundations.Program.SupplierTower
