module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerFullOrbits
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerFullOrbitsL4b
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerSumZeroOrbits
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bDivisorProductActionL4b
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bDivisorProductActionL4b2
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bDivisorProductQuotient
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerI1b
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorBinomialDescent
public import HodgeLean.Foundations.Program.SchoenTowerL1bDeckOriginal
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerInitial
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorProductSquare
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorProductDescent
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorProductRootCharacter
public import HodgeLean.Foundations.Program.SchoenTowerL1bTransportCharacterRoot
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorGenericStalk
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorSymmetricOrders
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorQuotientRatio
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalFactorial
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorBranchNonzero
public import HodgeLean.Foundations.Program.SchoenTowerL1bBranchEquations
public import HodgeLean.Foundations.Program.SchoenTowerL1bTransportOrderReduction
public import HodgeLean.Foundations.Program.SchoenTowerL1bTransportConstants
public import HodgeLean.Foundations.Program.SchoenTowerL1bDeckGeneric
public import HodgeLean.Foundations.Program.SchoenTowerL1bRotationStalkCharacter
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalMaps
public import HodgeLean.Foundations.Program.SchoenTowerInertiaSuppliers
public import HodgeLean.Foundations.Program.SchoenTowerGeometryDefs
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerRoots
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerCancellation
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerRescaling
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerBranchRestriction
public import HodgeLean.Foundations.Program.SchoenTowerL1bTowerGenerators
public import HodgeLean.Foundations.Program.SchoenCycleFixedStalkScalars
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalRamifiedFraction
public import HodgeLean.Foundations.Program.SchoenTowerL1bLocalKummerEmbedding
public import HodgeLean.Foundations.Program.SchoenTowerL1bClosedPrimeExpansion
public import HodgeLean.Foundations.Program.SchoenTowerL1bLocalScalarSelection

/-! # Supplier-chart retype of the L1b divisor retained binomial, product reference and quotient incidence orders
Group-generic copies, over `S : SupplierChartData G` of any finite group `G`, of
`s2v_l1b_divisor_retained_binomial` (`SchoenTowerL1bDivisorRetainedBinomial`),
`s2v_l1b_divisor_product_reference` (`SchoenTowerL1bDivisorProductReference`) and
`s2v_l1b_divisor_quotient_incidence_orders` (`SchoenTowerL1bDivisorQuotientIncidenceOrders`).
Substitutions: `S : g32p_Supplier ↦ S : SupplierChartData G`,
`[MulAction g32p_G C] ↦ [MulAction G C]`, `g32p_exponents S ↦ supplier_chart_exponents S`,
`s2_action ↦ supplierChart_s2_action`, `s2_delta ↦ supplierChart_s2_delta`, and the G32-typed suppliers
`s2v_l1b_full_coordinate_categorical_quotient`, `s2v_l1b_residual_categorical_quotient`,
`s2v_l1b_sum_zero_point_orbits`, `s2v_l1b_residual_order_of_orbits`, `s2v_l1b_divisor_curve_character_all`,
`s2v_l1b_divisor_product_function_quotient`, `s2v_l1b_divisor_product_residual_character`,
`s2v_l1b_divisor_original_generator` and `s2v_l1b_divisor_residual_quotient` ↦ their `SupplierTower` copies
(units T11, T9, T6, T5, T8, T12, T12, T10 and T12). The proofs are the originals; the originals are unchanged.
Retype unit T13.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry HodgeLean.Adapters
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

section RetainedBinomial
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained original quotient square gives the base coefficient of a character power.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_retained_binomial` over a supplier
chart `S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_divisor_retained_binomial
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
    (hqinv : ∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
      ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v τ ≫ q = q)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
        ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v τ ≫ f = f) →
      ∃! u : W ⟶ T, q ≫ u = f)
    (γ : g3_power Z n ⟶ B) (hγsurj : Function.Surjective (Point.map γ))
    (hγinv : ∀ τ, s2_permute Z n τ ≫ γ = γ)
    (hγ : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Z n ⟶ T),
      (∀ τ, s2_permute Z n τ ≫ f = f) → ∃! u : B ⟶ T, γ ≫ u = f)
    (β : W ⟶ B) [IsFinite β.left]
    (hβ : q ≫ β = s2_powerMap p n ≫ γ)
    (d : W ⟶ W) (hd : d ≫ β = β)
    (hgen : q ≫ d = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1 ≫ q)
    (κ : B.left.functionField ⟶ W.left.functionField)
    (hκ : Spec.map κ ≫ B.left.fromSpecStalk (genericPoint B.left) =
      W.left.fromSpecStalk (genericPoint W.left) ≫ β.left)
    (τ : W.left.functionField ≃+* W.left.functionField)
    (hτ : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      W.left.fromSpecStalk (genericPoint W.left) =
      W.left.fromSpecStalk (genericPoint W.left) ≫ d.left)
    (t ξ : W.left.functionField) (hξ : ξ ^ S.m = 1) (htξ : τ t = ξ * t) :
    ∃ v : B.left.functionField, t ^ S.m = κ.hom v := by
  haveI : IsDominant β.left := n1bc_dominant_of_points_surjective β
    (n1bc_originalCover_points_surjective p hpsurj n q γ hγsurj β hβ)
  have hκeq : κ = s2v_l1b_functionFieldPullback β.left := by
    apply Spec.map_injective
    apply (cancel_mono (B.left.fromSpecStalk (genericPoint B.left))).mp
    rw [hκ, s2v_l1b_functionFieldPullback_generic_square]
  haveI : Epi q := by
    constructor
    intro T f g hfg
    have hi : ∀ v τ, ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v τ ≫ (q ≫ f) = q ≫ f := by
      intro v τ hv
      rw [← Category.assoc, hqinv v τ hv]
    exact (hq T (q ≫ f) hi).unique rfl hfg.symm
  haveI : IsFinite (q ≫ β).left := by
    change IsFinite (q.left ≫ β.left)
    infer_instance
  have hfull := SupplierTower.s2v_l1b_full_coordinate_categorical_quotient S Y Z B a e ha1 hamul
    p hp hpsurj hporbit n γ hγsurj hγinv hγ (q ≫ β) hβ
  have hcat := SupplierTower.s2v_l1b_residual_categorical_quotient S Y W B a e ha1 hamul
    n hn q β d hqinv hgen hfull
  have horbits := SupplierTower.s2v_l1b_sum_zero_point_orbits S Y W a e ha1 hamul n q hqinv hq
  have hord := SupplierTower.s2v_l1b_residual_order_of_orbits S Y W a e ha1 hamul hinj
    n hn q d hgen horbits (by have := S.three_le; omega)
  have hdPow : End.of d ^ S.m = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
  haveI : IsIso d := (isUnit_iff_isIso (End.of d)).mp
    (IsUnit.of_pow_eq_one hdPow (NeZero.ne S.m))
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
    (x := genericPoint B.left) (U := ⊤) trivial
  letI : Nonempty U := ⟨⟨genericPoint B.left, hxU⟩⟩
  obtain ⟨v, hv⟩ := s2v_l1b_divisor_generator_binomial W B β d hd hcat ⟨U, hU⟩
    τ hτ t ξ S.m hξ htξ
  exact ⟨v, by rw [hκeq]; exact hv.symm⟩

end RetainedBinomial

section ProductReference
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A signed original curve generator supplies a descended reference function and its symmetric coefficient.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_product_reference` over a supplier
chart `S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_divisor_product_reference
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z W B : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [IsIntegral Z.left] [IsIntegral W.left] [IsIntegral B.left]
    [IsProjective Y.hom] [IsProjective Z.hom] [IsProjective W.hom] [IsProjective B.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (p : Y ⟶ Z) (hpsurj : Function.Surjective (Point.map p))
    (n : ℕ) (hn : 0 < n)
    [IsIntegral (g3_power Y n).left] [IsIntegral (g3_power Z n).left]
    (q : g3_power Y n ⟶ W) [IsFinite q.left]
    (hqsurj : Function.Surjective (Point.map q))
    (hqinv : ∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
      ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v σ ≫ q = q)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
        ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v σ ≫ f = f) →
      ∃! b : W ⟶ T, q ≫ b = f)
    (γ : g3_power Z n ⟶ B) [IsFinite γ.left]
    (hγsurj : Function.Surjective (Point.map γ))
    (hγinv : ∀ σ, s2_permute Z n σ ≫ γ = γ)
    (hγ : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Z n ⟶ T),
      (∀ σ, s2_permute Z n σ ≫ f = f) → ∃! b : B ⟶ T, γ ≫ b = f)
    (β : W ⟶ B) (hβ : q ≫ β = s2_powerMap p n ≫ γ)
    (d : W ⟶ W) (hgen : q ≫ d = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1 ≫ q)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (κZ : Z.left.functionField ⟶ Y.left.functionField)
    (hκZ : Spec.map κZ ≫ Z.left.fromSpecStalk (genericPoint Z.left) =
      Y.left.fromSpecStalk (genericPoint Y.left) ≫ p.left)
    (τY : Y.left.functionField ≃+* Y.left.functionField)
    (hτY : Spec.map (CommRingCat.ofHom τY.toRingHom) ≫
      Y.left.fromSpecStalk (genericPoint Y.left) =
      Y.left.fromSpecStalk (genericPoint Y.left) ≫ (a (e.symm (.ofAdd (1 : ZMod S.m)))).left)
    (u : Y.left.functionField) (v : Z.left.functionField) (hu : u ≠ 0)
    (hpow : u ^ S.m = κZ.hom v)
    (huchar : τY u = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
      Y.left.germToFunctionField ⊤).hom
        (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))) * u)
    (τ : W.left.functionField ≃+* W.left.functionField)
    (hτ : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      W.left.fromSpecStalk (genericPoint W.left) =
        W.left.fromSpecStalk (genericPoint W.left) ≫ d.left) :
    letI : IsDominant q.left := n1bc_dominant_of_points_surjective q hqsurj
    letI : IsDominant γ.left := n1bc_dominant_of_points_surjective γ hγsurj
    letI : IsDominant β.left := n1bc_dominant_of_points_surjective β
      (n1bc_originalCover_points_surjective p hpsurj n q γ hγsurj β hβ)
    ∃ (w : W.left.functionField) (b : B.left.functionField), w ≠ 0 ∧ b ≠ 0 ∧
      s2v_l1b_functionFieldPullback q.left w = s2v_l1b_divisor_product_function Y n u ∧
      s2v_l1b_functionFieldPullback γ.left b = s2v_l1b_divisor_product_function Z n v ∧
      w ^ S.m = s2v_l1b_functionFieldPullback β.left b ∧
      τ w = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ W.hom.appTop ≫ W.left.germToFunctionField ⊤).hom
        (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))) * w := by
  letI : IsDominant p.left := n1bc_dominant_of_points_surjective p hpsurj
  letI : IsDominant q.left := n1bc_dominant_of_points_surjective q hqsurj
  letI : IsDominant γ.left := n1bc_dominant_of_points_surjective γ hγsurj
  letI : IsDominant β.left := n1bc_dominant_of_points_surjective β
    (n1bc_originalCover_points_surjective p hpsurj n q γ hγsurj β hβ)
  letI : IsDominant (s2_powerMap p n).left := n1bc_dominant_of_points_surjective _
    (s2_powerMap_point_surjective p hpsurj n)
  let ζ := Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))
  obtain ⟨χ, hχ⟩ := s2v_l1b_divisor_character_of_primitive_root (NeZero.ne S.m) ζ
    (s2v_l1b_signed_character_primitive S.m (NeZero.ne S.m) s hs)
  have heigen := SupplierTower.s2v_l1b_divisor_curve_character_all S Y a e ha1 hamul χ τY hτY u
    (by rw [hχ]; exact huchar)
  obtain ⟨w, hw0, hw⟩ := SupplierTower.s2v_l1b_divisor_product_function_quotient S Y W a e ha1 hamul
    n q hqinv hq χ u hu heigen
  have hκeq := s2v_l1b_divisor_generic_map p.left κZ hκZ
  have hpow' : u ^ S.m = s2v_l1b_functionFieldPullback p.left v := by
    simpa only [hκeq] using hpow
  obtain ⟨b, hb0, hb, _⟩ := s2v_l1b_divisor_product_binomial_descent Y Z B p n γ hγinv hγ u v S.m hu hpow'
  refine ⟨w, b, hw0, hb0, hw, hb, ?_, ?_⟩
  · exact s2v_l1b_divisor_product_descended_power Y Z W B p n q γ β hβ u v S.m hpow' w b hw hb
  · letI : IsIso (Spec.map (CommRingCat.ofHom τ.toRingHom)) :=
      (Scheme.Spec.mapIso τ.toCommRingCatIso.op).isIso_hom
    letI : IsDominant (W.left.fromSpecStalk (genericPoint W.left)) := s2_genericPointMorphism_dominant W.left
    haveI : IsDominant (W.left.fromSpecStalk (genericPoint W.left) ≫ d.left) := by
      rw [← hτ]
      infer_instance
    letI : IsDominant d.left := IsDominant.of_comp (W.left.fromSpecStalk (genericPoint W.left)) d.left
    have H := SupplierTower.s2v_l1b_divisor_product_residual_character S Y W a e ha1 hamul n hn q d hgen τ hτ χ u heigen w hw
    rw [hχ] at H
    exact H

end ProductReference

section QuotientIncidenceOrders
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000
open CategoryTheory.Limits
open scoped Manifold ContDiff OnePoint Classical

/-- The branch germs at the quotient point are nonzero, and the quotient incidence orders of a residual
character function agree mod `m` with the exponent-weighted branch orders.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_quotient_incidence_orders` over a supplier
chart `S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_divisor_quotient_incidence_orders
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z W₀ B₀ : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsIntegral W₀.left] [IsProjective W₀.hom]
    [IsIntegral B₀.left] [Smooth B₀.hom] [IsProjective B₀.hom]
    (hdimY : TopologicalSpace.dim Y.left = 1)
    (hdimZ : TopologicalSpace.dim Z.left = 1)
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a)
    (p₀ : Y ⟶ Z) [IsFinite p₀.left]
    (hp₀ : ∀ u, a u ≫ p₀ = p₀)
    (hpsurj : Function.Surjective (Point.map p₀))
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p₀ x = Point.map p₀ y ↔
      ∃ u, Point.map (a u) x = y)
    (C : Type) [TopologicalSpace C] [MulAction G C]
    [ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
    (eY : rsq_Quot S.χ.ker C ≃ₜ ComplexPoint Y)
    (hpointAction : ∀ u y, Point.map (a u) (eY y) = eY (u • y))
    (r : ℕ) (σ : Fin (2 * r) ≃ Fin (supplier_chart_exponents S).length)
    (y : Fin (supplier_chart_exponents S).length → rsq_Quot S.χ.ker C)
    (rot : Fin (supplier_chart_exponents S).length → S.H ⧸ S.χ.ker)
    (hrot : ∀ t, b4_IsRotGen ℂ (y t) (rot t) ∧
      e (rot t) = Multiplicative.ofAdd ((supplier_chart_exponents S).get (t) : ZMod S.m))
    (hy : Function.Injective (fun t => Point.map p₀ (eY (y t))))
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ t, Point.map p₀ (eY z) = Point.map p₀ (eY (y t)))
    (hexp : ∀ t : Fin (supplier_chart_exponents S).length, 0 < (supplier_chart_exponents S).get (t) ∧ (supplier_chart_exponents S).get (t) < S.m)
    (hpair : ∀ i : Fin r,
      (supplier_chart_exponents S).get (σ ⟨2 * i.val, by omega⟩) +
      (supplier_chart_exponents S).get (σ ⟨2 * i.val + 1, by omega⟩) = S.m)
    (h : ℕ) (hh : 0 < h + 1)
    (q₀ : g3_power Y (h + 1) ⟶ W₀) [IsFinite q₀.left]
    (hqsurj : Function.Surjective (Point.map q₀))
    (hqinv : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
      ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ q₀ = q₀)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ T),
      (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
        ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ f = f) →
      ∃! u : W₀ ⟶ T, q₀ ≫ u = f)
    (γ : g3_power Z (h + 1) ⟶ B₀) [IsFinite γ.left]
    (hγsurj : Function.Surjective (Point.map γ))
    (hγinv : ∀ τ, s2_permute Z (h + 1) τ ≫ γ = γ)
    (hγ : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Z (h + 1) ⟶ T),
      (∀ τ, s2_permute Z (h + 1) τ ≫ f = f) →
      ∃! u : B₀ ⟶ T, γ ≫ u = f)
    (β₀ : W₀ ⟶ B₀) [IsFinite β₀.left]
    (hβ₀ : q₀ ≫ β₀ = s2_powerMap p₀ (h + 1) ≫ γ)
    (d₀ : W₀ ⟶ W₀) (hd₀ : d₀ ≫ β₀ = β₀)
    (hgenerator : q₀ ≫ d₀ =
      supplierChart_s2_action S Y a e (h + 1) (supplierChart_s2_delta S (h + 1) hh 1) 1 ≫ q₀)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hcomparison :
    ∀ j : Fin (supplier_chart_exponents S).length,
      let p := (eY (y j)).left (IsLocalRing.closedPoint ℂ)
      ∃ (hp : (a (rot j)).left p = p)
        (ι : Y.left.presheaf.stalk p →+* PowerSeries ℂ),
        Function.Injective ι ∧
        (∃ u : Y.left.presheaf.stalk p, ι u = PowerSeries.X) ∧
        (∀ c : ℂ, ι (HodgeLean.Foundations.Curves.stalkC p c) = PowerSeries.C c) ∧
        ∀ v : Y.left.presheaf.stalk p,
          ι (s2e_fixed_point_stalkPullback Y.left (a (rot j)).left p hp v) =
            PowerSeries.rescale
              (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) /
                (orderOf (rot j) : ℂ))) (ι v))
    (t : W₀.left.functionField) (τ : W₀.left.functionField ≃+* W₀.left.functionField)
    (ht : t ≠ 0)
    (hτ : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      W₀.left.fromSpecStalk (genericPoint W₀.left) =
      W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ d₀.left)
    (hcharacter : τ t = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ W₀.hom.appTop ≫
      W₀.left.germToFunctionField ⊤).hom
      (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))) * t)
    (hcurve : ∀ (κZ : Z.left.functionField ⟶ Y.left.functionField)
      (τY : Y.left.functionField ≃+* Y.left.functionField)
      (u : Y.left.functionField) (v : Z.left.functionField),
      Spec.map κZ ≫ Z.left.fromSpecStalk (genericPoint Z.left) =
        Y.left.fromSpecStalk (genericPoint Y.left) ≫ p₀.left →
      Spec.map (CommRingCat.ofHom τY.toRingHom) ≫
          Y.left.fromSpecStalk (genericPoint Y.left) =
        Y.left.fromSpecStalk (genericPoint Y.left) ≫
          (a (e.symm (Multiplicative.ofAdd (1 : ZMod S.m)))).left →
      u ≠ 0 → u ^ S.m = κZ.hom v →
      τY u = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
        Y.left.germToFunctionField ⊤).hom
          (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))) * u →
      ∀ (z₀ : ComplexPoint Z) (A B : Z.left.presheaf.stalk z₀.underlying),
        A ≠ 0 → B ≠ 0 →
        v = algebraMap (Z.left.presheaf.stalk z₀.underlying) Z.left.functionField A /
          algebraMap (Z.left.presheaf.stalk z₀.underlying) Z.left.functionField B →
        ∀ π : Z.left.presheaf.stalk z₀.underlying, _root_.Prime π →
        Int.ModEq (S.m : ℤ)
          (((emultiplicity π A).toNat : ℤ) - ((emultiplicity π B).toNat : ℤ))
          (∑ j, if Point.map p₀ (eY (y j)) = z₀
            then ((supplier_chart_exponents S).get j : ℤ) else 0))
    (κ₀ : B₀.left.functionField ⟶ W₀.left.functionField)
    (hκ₀ : Spec.map κ₀ ≫ B₀.left.fromSpecStalk (genericPoint B₀.left) =
      W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ β₀.left)
    (x₀ : ComplexPoint B₀) (V₀ : B₀.left.affineOpens)
    (hx₀ : x₀.underlying ∈ V₀.1) (g₀ : Fin (2 * r) → Γ(B₀.left, V₀))
    (hg₀ : ∀ j, (s2c_branchIdeal Z B₀ h γ
      (Point.map p₀ (eY (y (σ j))))).ideal V₀ = Ideal.span {g₀ j})
    (A B : B₀.left.presheaf.stalk x₀.underlying) (hA : A ≠ 0) (hB : B ≠ 0)
    (hpow : t ^ S.m =
      s2v_l1b_kval_stalkMap (K := W₀.left.functionField) B₀.left x₀.underlying κ₀ A /
      s2v_l1b_kval_stalkMap (K := W₀.left.functionField) B₀.left x₀.underlying κ₀ B) :
    let g := fun j => (B₀.left.presheaf.germ V₀.1 x₀.underlying hx₀).hom (g₀ j)
    (∀ j, g j ≠ 0) ∧
    ∀ p : B₀.left.presheaf.stalk x₀.underlying, Prime p →
      Int.ModEq (S.m : ℤ)
        (((emultiplicity p A).toNat : ℤ) - ((emultiplicity p B).toNat : ℤ))
        (∑ j, ((supplier_chart_exponents S).get (σ j) : ℤ) *
          ((emultiplicity p (g j)).toNat : ℤ)) := by
  refine ⟨?_, ?_⟩
  · intro j
    exact s2v_l1b_divisor_branch_germ_ne_zero Z B₀ hdimZ h γ hγsurj hγinv hγ
      (Point.map p₀ (eY (y (σ j)))) x₀ V₀ hx₀ (g₀ j) (hg₀ j)
  · obtain ⟨κZ, τY, u, v, hκZ, hτY, hu, huv, huchar⟩ :=
      SupplierTower.s2v_l1b_divisor_original_generator S Y Z a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit s hs
    have hcurveOrders := hcurve κZ τY u v hκZ hτY hu huv huchar
    letI : IsDominant q₀.left := n1bc_dominant_of_points_surjective q₀ hqsurj
    letI : IsDominant γ.left := n1bc_dominant_of_points_surjective γ hγsurj
    letI : IsDominant β₀.left := n1bc_dominant_of_points_surjective β₀
      (n1bc_originalCover_points_surjective p₀ hpsurj (h + 1) q₀ γ hγsurj β₀ hβ₀)
    obtain ⟨w, b, hw, hb, hqw, hγb, hwb, hwchar⟩ :=
      SupplierTower.s2v_l1b_divisor_product_reference S Y Z W₀ B₀ a e ha1 hamul p₀ hpsurj
        (h + 1) hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hgenerator
        s hs κZ hκZ τY hτY u v hu huv huchar τ hτ
    obtain ⟨C₀, D₀, hD, hCD⟩ := IsFractionRing.div_surjective
      (B₀.left.presheaf.stalk x₀.underlying) b
    have hD₀ : D₀ ≠ 0 := nonZeroDivisors.ne_zero hD
    have hC₀ : C₀ ≠ 0 := by
      intro hz
      rw [hz, map_zero, zero_div] at hCD
      exact hb hCD.symm
    have hwm : w ^ S.m =
        s2v_l1b_kval_stalkMap B₀.left x₀.underlying (s2v_l1b_functionFieldPullback β₀.left) C₀ /
        s2v_l1b_kval_stalkMap B₀.left x₀.underlying (s2v_l1b_functionFieldPullback β₀.left) D₀ := by
      rw [hwb, s2v_l1b_kval_stalkMap, RingHom.comp_apply, RingHom.comp_apply,
        ← map_div₀, hCD]
    have hκeq := s2v_l1b_divisor_generic_map β₀.left κ₀ hκ₀
    have htm := hpow
    rw [hκeq] at htm
    obtain ⟨hdiso, hcat⟩ := SupplierTower.s2v_l1b_divisor_residual_quotient S Y Z W₀ B₀ a e
      ha1 hamul hinj p₀ hp₀ hpsurj hporbit (h + 1) hh q₀ hqinv hq γ hγsurj hγinv hγ
      β₀ hβ₀ d₀ hgenerator
    letI : IsIso d₀ := hdiso
    letI := s2v_l1b_kval_stalk_factorial B₀ x₀.underlying
    let ζ := Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))
    let cW : CommRingCat.of ℂ ⟶ W₀.left.functionField :=
      (Scheme.ΓSpecIso ↧ℂ).inv ≫ W₀.hom.appTop ≫ W₀.left.germToFunctionField ⊤
    have hξ : cW.hom ζ ≠ 0 := by
      simpa only [map_zero] using cW.hom.injective.ne (Complex.exp_ne_zero _)
    have hv : v ≠ 0 := by
      intro hz
      rw [hz, map_zero] at huv
      exact pow_ne_zero S.m hu huv
    have hgeo := s2v_l1b_divisor_symmetric_product_orders Z B₀ hdimZ h γ hγsurj hγinv hγ
      (fun j : Fin (2 * r) => Point.map p₀ (eY (y (σ j)))) (hy.comp σ.injective)
      (fun j => (supplier_chart_exponents S).get (σ j)) S.m v hv
      (by
        intro z C D hC hD hvCD π hπ
        have H := hcurveOrders z C D hC hD hvCD π hπ
        rw [← Equiv.sum_comp σ (fun j => if Point.map p₀ (eY (y j)) = z
          then ((supplier_chart_exponents S).get j : ℤ) else 0)] at H
        exact H)
      b hγb x₀ V₀ hx₀ g₀ hg₀ C₀ D₀ hC₀ hD₀ hCD.symm
    intro p hp
    have hres := s2v_l1b_divisor_quotient_character_residue W₀ B₀ β₀ d₀ hd₀ hcat τ hτ
      t w (cW.hom ζ) ht hw hξ hcharacter hwchar x₀.underlying
      A B C₀ D₀ hA hB hC₀ hD₀ S.m htm hwm p hp
    exact hres.trans (hgeo p hp)

end QuotientIncidenceOrders

end HodgeLean.Foundations.Program.SupplierTower
