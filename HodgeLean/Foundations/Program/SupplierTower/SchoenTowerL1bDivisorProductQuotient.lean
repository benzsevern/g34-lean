module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierTower.SchoenSumZeroAction
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCycleGeometryChecks
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1a
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bDivisorProductActionL4b2
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerFullOrbits
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerFullOrbitsL4b
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerSumZeroOrbits
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerQuotientField
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerAction
public import HodgeLean.Foundations.Program.SchoenTowerL1bTransportConstants
public import HodgeLean.Foundations.Program.SchoenTowerL1bTransportQuotientAction
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorProductFunction

/-! # Supplier-chart retype of the L1b divisor product quotient, residual character and residual quotient
Group-generic copies, over `S : SupplierChartData G` of any finite group `G`, of
`s2v_l1b_divisor_product_function_quotient` (`SchoenTowerL1bDivisorProductQuotient`),
`s2v_l1b_divisor_product_residual_character` (`SchoenTowerL1bDivisorProductResidual`) and
`s2v_l1b_divisor_residual_quotient` (`SchoenTowerL1bDivisorResidualQuotient`).
Substitutions: `S : g32p_Supplier ↦ S : SupplierChartData G`,
`s2_action ↦ supplierChart_s2_action`, `s2_delta ↦ supplierChart_s2_delta`, and the G32-typed suppliers
`s2v_l1b_divisor_original_action`, `s2_coordinateActionIso`, `s2_check_delta_sum`,
`s2v_l1b_divisor_product_function_sum_zero`, `s2v_l1b_divisor_product_function_character`,
`s2v_l1b_full_coordinate_categorical_quotient`, `s2v_l1b_residual_categorical_quotient`,
`s2v_l1b_sum_zero_point_orbits` and `s2v_l1b_residual_order_of_orbits` ↦ their `SupplierTower` copies
(units T3, U3, main, T11, T11, T11, T9, T6 and T5). The proofs are the originals; the originals are unchanged.
Retype unit T12.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry HodgeLean.Adapters
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

section ProductQuotient
set_option maxHeartbeats 400000

/-- A coordinate product with a common character descends through the actual sum-zero quotient.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_product_function_quotient` over a supplier
chart `S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_divisor_product_function_quotient
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [IsIntegral W.left] [LocallyOfFiniteType Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) [IsIntegral (g3_power Y n).left]
    (q : g3_power Y n ⟶ W) [IsFinite q.left] [IsDominant q.left]
    (hqinv : ∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
      ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v σ ≫ q = q)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
        ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v σ ≫ f = f) →
      ∃! b : W ⟶ T, q ≫ b = f)
    (χ : Multiplicative (ZMod S.m) →* ℂˣ) (u : Y.left.functionField)
    (hu : u ≠ 0)
    (heigen : ∀ g,
      letI : IsIso (a g) :=
        (s2v_l1b_divisor_original_action S Y a ha1 hamul g).asIso.isIso_hom
      s2v_l1b_functionFieldPullback (a g).left u =
        ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
          Y.left.germToFunctionField ⊤).hom (χ (e g) : ℂ) * u) :
    ∃ w : W.left.functionField, w ≠ 0 ∧
      s2v_l1b_functionFieldPullback q.left w =
        s2v_l1b_divisor_product_function Y n u := by
  letI : ∀ g, IsIso (a g) := fun g =>
    (s2v_l1b_divisor_original_action S Y a ha1 hamul g).asIso.isIso_hom
  let I := {v : Fin n → ZMod S.m // ∑ j, v j = 0} × Equiv.Perm (Fin n)
  let b (i : I) := supplierChart_s2_action S Y a e n i.1.val i.2
  letI : ∀ i : I, IsIso (b i) := fun i =>
    (s2_coordinateActionIso S Y a e ha1 hamul n i.1.val i.2).isIso_hom
  letI := (s2v_l1b_functionFieldPullback q.left).hom.toAlgebra
  have hcover (i : I) := s2v_l1b_cover_field_algEquiv q.left (b i).left
    (congrArg Over.Hom.left (hqinv i.1.val i.2 i.1.property))
  choose τ hτ using hcover
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
    (x := genericPoint W.left) (U := ⊤) trivial
  letI : Nonempty U := ⟨⟨genericPoint W.left, hxU⟩⟩
  obtain ⟨w, hw⟩ := s2v_l1b_categorical_quotient_fixed_rational_function
    (g3_power Y n) W q b (fun i => hqinv i.1.val i.2 i.1.property)
    (fun T f hf => hq T f (fun v σ hv => hf (⟨v, hv⟩, σ))) ⟨U, hU⟩ τ hτ
    (s2v_l1b_divisor_product_function Y n u) (fun i => by
      change (τ i).toRingHom _ = _
      rw [hτ i]
      exact s2v_l1b_divisor_product_function_sum_zero S Y a e n i.1.val i.2 χ u
        heigen i.1.property)
  refine ⟨w, ?_, hw⟩
  intro hz
  rw [hz, map_zero] at hw
  exact s2v_l1b_divisor_product_function_ne_zero Y n u hu hw.symm

end ProductQuotient

section ProductResidual
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The descended coordinate product has the specified residual generator character.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_product_residual_character` over a supplier
chart `S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_divisor_product_residual_character
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [IsIntegral W.left] [LocallyOfFiniteType Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) (hn : 0 < n) [IsIntegral (g3_power Y n).left]
    (q : g3_power Y n ⟶ W) [IsDominant q.left]
    (d : W ⟶ W) [IsDominant d.left]
    (hgen : q ≫ d = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1 ≫ q)
    (τ : W.left.functionField ≃+* W.left.functionField)
    (hτ : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      W.left.fromSpecStalk (genericPoint W.left) =
        W.left.fromSpecStalk (genericPoint W.left) ≫ d.left)
    (χ : Multiplicative (ZMod S.m) →* ℂˣ) (u : Y.left.functionField)
    (heigen : ∀ g,
      letI : IsIso (a g) :=
        (s2v_l1b_divisor_original_action S Y a ha1 hamul g).asIso.isIso_hom
      s2v_l1b_functionFieldPullback (a g).left u =
        ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
          Y.left.germToFunctionField ⊤).hom (χ (e g) : ℂ) * u)
    (w : W.left.functionField)
    (hw : s2v_l1b_functionFieldPullback q.left w = s2v_l1b_divisor_product_function Y n u) :
    τ w = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ W.hom.appTop ≫
      W.left.germToFunctionField ⊤).hom (χ (.ofAdd (1 : ZMod S.m)) : ℂ) * w := by
  letI : ∀ g, IsIso (a g) := fun g =>
    (s2v_l1b_divisor_original_action S Y a ha1 hamul g).asIso.isIso_hom
  let D := supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1
  letI : IsIso D :=
    (s2_coordinateActionIso S Y a e ha1 hamul n (supplierChart_s2_delta S n hn 1) 1).isIso_hom
  have H := s2v_l1b_divisor_product_function_character S Y a e n
    (supplierChart_s2_delta S n hn 1) 1 χ u heigen
  rw [s2_check_delta_sum] at H
  let cW : CommRingCat.of ℂ ⟶ W.left.functionField :=
    (Scheme.ΓSpecIso ↧ℂ).inv ≫ W.hom.appTop ≫ W.left.germToFunctionField ⊤
  have hconstants := s2v_l1b_generic_constants W (g3_power Y n)
    (s2v_l1b_functionFieldPullback q.left) (by
      rw [s2v_l1b_functionFieldPullback_generic_square, Category.assoc, Over.w])
  have hc := congrArg (fun f : CommRingCat.of ℂ ⟶ (g3_power Y n).left.functionField =>
    f.hom (χ (.ofAdd (1 : ZMod S.m)) : ℂ)) hconstants
  apply (s2v_l1b_functionFieldPullback q.left).hom.injective
  change s2v_l1b_functionFieldPullback q.left (τ.toRingHom w) =
    s2v_l1b_functionFieldPullback q.left (cW.hom (χ (.ofAdd (1 : ZMod S.m)) : ℂ) * w)
  calc
    _ = s2v_l1b_functionFieldPullback D.left (s2v_l1b_functionFieldPullback q.left w) :=
      (s2v_l1b_transport_quotient_field_action q.left D.left d.left
        (congrArg Over.Hom.left hgen) τ.toRingHom hτ w).symm
    _ = _ := by
      rw [hw, map_mul, hw]
      rw [H]
      exact congrArg (fun z => z * s2v_l1b_divisor_product_function Y n u) hc.symm

end ProductResidual

section ResidualQuotient
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The retained square presents the residual cover as a categorical quotient by its generator.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_residual_quotient` over a supplier
chart `S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_divisor_residual_quotient
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z W B : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsIntegral W.left] [IsProjective W.hom]
    [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a)
    (p : Y ⟶ Z) (hp : ∀ u, a u ≫ p = p)
    (hpsurj : Function.Surjective (Point.map p))
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p x = Point.map p y ↔
      ∃ u, Point.map (a u) x = y)
    (n : ℕ) (hn : 0 < n)
    (q : g3_power Y n ⟶ W) [IsFinite q.left]
    (hqinv : ∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
      ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v σ ≫ q = q)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
        ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v σ ≫ f = f) →
      ∃! b : W ⟶ T, q ≫ b = f)
    (γ : g3_power Z n ⟶ B) (hγsurj : Function.Surjective (Point.map γ))
    (hγinv : ∀ σ, s2_permute Z n σ ≫ γ = γ)
    (hγ : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Z n ⟶ T),
      (∀ σ, s2_permute Z n σ ≫ f = f) → ∃! b : B ⟶ T, γ ≫ b = f)
    (β : W ⟶ B) [IsFinite β.left] (hβ : q ≫ β = s2_powerMap p n ≫ γ)
    (d : W ⟶ W)
    (hgen : q ≫ d = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1 ≫ q) :
    IsIso d ∧ ∀ (T : Over (Spec ↧ℂ)) (f : W ⟶ T),
      d ≫ f = f → ∃! b : B ⟶ T, β ≫ b = f := by
  letI : Epi q := by
    constructor
    intro T f g hfg
    have hi : ∀ v σ, ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v σ ≫ (q ≫ f) = q ≫ f := by
      intro v σ hv
      rw [← Category.assoc, hqinv v σ hv]
    exact (hq T (q ≫ f) hi).unique rfl hfg.symm
  letI : IsFinite (q ≫ β).left := by
    change IsFinite (q.left ≫ β.left)
    infer_instance
  have hfull := s2v_l1b_full_coordinate_categorical_quotient S Y Z B a e ha1 hamul
    p hp hpsurj hporbit n γ hγsurj hγinv hγ (q ≫ β) hβ
  have hcat := s2v_l1b_residual_categorical_quotient S Y W B a e ha1 hamul
    n hn q β d hqinv hgen hfull
  have horbits := s2v_l1b_sum_zero_point_orbits S Y W a e ha1 hamul n q hqinv hq
  have hord := s2v_l1b_residual_order_of_orbits S Y W a e ha1 hamul hinj
    n hn q d hgen horbits (by have := S.three_le; omega)
  have hdPow : End.of d ^ S.m = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
  exact ⟨(isUnit_iff_isIso (End.of d)).mp
    (IsUnit.of_pow_eq_one hdPow (NeZero.ne S.m)), hcat⟩

end ResidualQuotient

end HodgeLean.Foundations.Program.SupplierTower
