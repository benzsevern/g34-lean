module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTowerGeometryDefs
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerAction
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerActionPowers
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerFinite
public import HodgeLean.Foundations.Program.SchoenTowerL1bRotationChosenCharacter
public import HodgeLean.Foundations.Program.SchoenTowerL1bTransportCharacterRoot
public import HodgeLean.Foundations.Program.SchoenTowerL1bTransportConstants
public import HodgeLean.Foundations.Program.SchoenTowerL1bDeckPowers
public import HodgeLean.Foundations.Program.SchoenTowerN1bcHelpers
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerI1a
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerI1aL4b
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerI1bAlignment
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerI1bTranslations
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1a
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.FunctionField

/-! # Supplier-chart retype of the I1b residual orbits, the I2a residual order and the L1b original generator
Group-generic copies, over `S : SupplierChartData G`, of
`HodgeLean.Foundations.Program.s2v_i1b_residual_quotient_orbits` (body from `SchoenTowerI1bProofs`),
`HodgeLean.Foundations.Program.s2v_i2a_residual_order_eq` (`SchoenTowerI2aResidualOrder`) and
`HodgeLean.Foundations.Program.s2v_l1b_divisor_original_generator`
(`SchoenTowerL1bDivisorOriginalGenerator`), which are stated over `g32p_Supplier`. The proofs are the
originals with the supplier retyped and the G32-typed suppliers replaced by the copies of units T1, T3
and T7 and of main's `SupplierTower` files; the originals are unchanged.
Each copy keeps its original's file-level options in its own section.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

section I1bResidualOrbits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Fibres of the retained original cover are bounded residual deck orbits. Source: Schoen (1988), §1, printed p. 5,
residual cyclic quotient; construction preceding Lemma 2.2, printed pp. 12–13, quotient diagram. Generic retype of
`HodgeLean.Foundations.Program.s2v_i1b_residual_quotient_orbits`. -/
theorem s2v_i1b_residual_quotient_orbits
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
      e (rot t) = Multiplicative.ofAdd ((supplier_chart_exponents S)[t] : ZMod S.m))
    (hy : Function.Injective (fun t => Point.map p₀ (eY (y t))))
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ t, Point.map p₀ (eY z) = Point.map p₀ (eY (y t)))
    (hexp : ∀ t : Fin (supplier_chart_exponents S).length, 0 < (supplier_chart_exponents S)[t] ∧ (supplier_chart_exponents S)[t] < S.m)
    (hpair : ∀ i : Fin r,
      (supplier_chart_exponents S)[σ ⟨2 * i.val, by omega⟩] +
      (supplier_chart_exponents S)[σ ⟨2 * i.val + 1, by omega⟩] = S.m)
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
    (B : Fin (r + 1) → Over (Spec ↧ℂ))
    [∀ i, IsIntegral (B i).left] [∀ i, Smooth (B i).hom]
    [∀ i, IsProjective (B i).hom]
    (e₀ : B 0 ≅ B₀) (b : ∀ i : Fin r, B i.succ ⟶ B i.castSucc)
    (D : ∀ i, Fin (2 * r) → (B i).left.IdealSheafData)
    (hD₀ : ∀ t, D 0 t =
      (s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ t))))).comap e₀.hom.left)
    (htransform : ∀ (i : Fin r) t, D i.succ t = s2c_strictTransform (b i).left
      (D i.castSucc t) (D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩))
    (hcartier : ∀ (i : Fin r) (x : (B i.succ).left),
      let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩
      ∃ U : (B i.succ).left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap (b i).left).ideal U) ≃ₗ[Γ((B i.succ).left, U)]
          Γ((B i.succ).left, U)))
    (hblowup : ∀ (i : Fin r) (T : Over (Spec ↧ℂ)) (f : T ⟶ B i.castSucc),
      let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩
      (∀ x : T.left, ∃ U : T.left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap f.left).ideal U) ≃ₗ[Γ(T.left, U)] Γ(T.left, U))) →
      ∃! u : T ⟶ B i.succ, u ≫ b i = f)
    (η : ∀ i, Spec W₀.left.functionField ⟶ (B i).left)
    [∀ i, QuasiCompact (η i)] [∀ i, QuasiSeparated (η i)]
    (hη₀ : η 0 ≫ e₀.hom.left = W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ β₀.left)
    (hη : ∀ i : Fin r, η i.succ ≫ (b i).left = η i.castSucc)
    (eW : s2b_normalizationOver (B 0) (η 0) ≅ W₀)
    (heW : eW.hom ≫ β₀ = s2b_normalizationMap (B 0) (η 0) ≫ e₀.hom)
    (hgeneric : (η 0).toNormalization ≫ eW.hom.left =
      W₀.left.fromSpecStalk (genericPoint W₀.left))
    (w : ∀ i : Fin r, s2b_normalizationOver (B i.succ) (η i.succ) ⟶
      s2b_normalizationOver (B i.castSucc) (η i.castSucc))
    (hw : ∀ i : Fin r, (η i.succ).toNormalization ≫ (w i).left =
      (η i.castSucc).toNormalization)
    (d : ∀ i, s2b_normalizationOver (B i) (η i) ⟶ s2b_normalizationOver (B i) (η i))
    (hd : ∀ i, d i ≫ s2b_normalizationMap (B i) (η i) = s2b_normalizationMap (B i) (η i))
    (hdinit : d 0 ≫ eW.hom = eW.hom ≫ d₀)
    (hdw : ∀ i : Fin r, d i.succ ≫ w i = w i ≫ d i.castSucc)
    (horder : ∀ i, (End.of (d i)) ^ S.m = 1)
    (i : Fin r) :
    ∀ x y : ComplexPoint W₀,
      Point.map β₀ x = Point.map β₀ y ↔
        ∃ n : ℕ, n < S.m ∧ (Point.map d₀)^[n] x = y := by
  have hqOrbits :=
    SupplierTower.s2v_i1a_original_quotient_orbits S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i
  have hγOrbits :=
    SupplierTower.s2v_i1a_symmetric_quotient_orbits S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i
  intro x y
  constructor
  · intro hxy
    obtain ⟨u, rfl⟩ := hqsurj x
    obtain ⟨v, rfl⟩ := hqsurj y
    have hp : Point.map γ (Point.map (s2_powerMap p₀ (h + 1)) u) =
        Point.map γ (Point.map (s2_powerMap p₀ (h + 1)) v) := by
      simpa only [Point.map, Category.assoc, hβ₀] using hxy
    obtain ⟨τ, hτ⟩ := (hγOrbits _ _).mp hp
    obtain ⟨c, hc⟩ := SupplierTower.s2v_i1b_align_points S Y Z a e p₀ hporbit (h + 1) u v τ hτ
    let t : ZMod S.m := ∑ j, c j
    refine ⟨t.val, ZMod.val_lt t, ?_⟩
    rw [SupplierTower.s2v_residual_generator_iterate S Y W₀ a e ha1 hamul (h + 1) hh q₀ d₀ hgenerator]
    have he := SupplierTower.s2v_action_quotient_delta_sum S Y W₀ a e ha1 hamul (h + 1) hh q₀ hqinv c τ
    have ht : (t.val : ZMod S.m) = ∑ j, c j := ZMod.natCast_zmod_val t
    rw [ht]
    calc
      Point.map q₀ (Point.map (supplierChart_s2_action S Y a e (h + 1)
          (supplierChart_s2_delta S (h + 1) hh (∑ j, c j)) 1) u) =
          Point.map q₀ (Point.map (supplierChart_s2_action S Y a e (h + 1) c τ) u) := by
        exact (congrArg (fun f => u ≫ f) he).symm
      _ = Point.map q₀ v := congrArg (Point.map q₀) hc
  · rintro ⟨n, hn, rfl⟩
    have hinv (z : ComplexPoint W₀) : Point.map β₀ (Point.map d₀ z) = Point.map β₀ z := by
      change (z ≫ d₀) ≫ β₀ = z ≫ β₀
      rw [Category.assoc, hd₀]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', hinv]
      exact ih (by omega)

end I1bResidualOrbits

section I2aResidualOrder
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained residual deck map has full supplier order.
Source: Schoen (1988), section 1, the residual cyclic action, detected on diagonal tuples.
Generic retype of `HodgeLean.Foundations.Program.s2v_i2a_residual_order_eq`. -/
theorem s2v_i2a_residual_order_eq
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    [IsReduced Y.left] [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a)
    (n : ℕ) (hn : 0 < n) (q : g3_power Y n ⟶ W)
    (hq : ∀ x z : ComplexPoint (g3_power Y n),
      Point.map q x = Point.map q z →
        ∃ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
          (∑ i, v i = 0) ∧ Point.map (supplierChart_s2_action S Y a e n v τ) x = z)
    (d : W ⟶ W)
    (hgenerator : q ≫ d = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1 ≫ q)
    (hperiod : (End.of d) ^ S.m = 1) : orderOf (End.of d) = S.m := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hperiod)
  exact SupplierTower.s2v_i2a_residual_period_dvd S Y W a e ha1 hamul hinj n hn q hq d
    hgenerator _ (pow_orderOf_eq_one _)

end I2aResidualOrder

section L1bOriginalGenerator
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original cover has a nonzero binomial function for the specified signed character.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_original_generator`. -/
theorem s2v_l1b_divisor_original_generator
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a)
    (p : Y ⟶ Z) [IsFinite p.left] (hp : ∀ u, a u ≫ p = p)
    (hpsurj : Function.Surjective (Point.map p))
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p x = Point.map p y ↔
      ∃ u, Point.map (a u) x = y)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ (κ : Z.left.functionField ⟶ Y.left.functionField)
      (τ : Y.left.functionField ≃+* Y.left.functionField)
      (u : Y.left.functionField) (v : Z.left.functionField),
      (Spec.map κ ≫ Z.left.fromSpecStalk (genericPoint Z.left) =
        Y.left.fromSpecStalk (genericPoint Y.left) ≫ p.left) ∧
      (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
        Y.left.fromSpecStalk (genericPoint Y.left) =
        Y.left.fromSpecStalk (genericPoint Y.left) ≫
          (a (e.symm (Multiplicative.ofAdd (1 : ZMod S.m)))).left) ∧
      u ≠ 0 ∧ u ^ S.m = κ.hom v ∧
      τ u = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
        Y.left.germToFunctionField ⊤).hom
        (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))) * u := by
  haveI : IsDominant p.left := n1bc_dominant_of_points_surjective p hpsurj
  obtain ⟨κ, hκ, hdata⟩ :=
    SupplierTower.s2v_l1b_divisor_original_degree S Y Z a e ha1 hamul hinj p hp hpsurj hporbit
  have hκeq : κ = s2v_l1b_functionFieldPullback p.left := by
    apply Spec.map_injective
    apply (cancel_mono (Z.left.fromSpecStalk (genericPoint Z.left))).mp
    rw [hκ, s2v_l1b_functionFieldPullback_generic_square]
  rw [hκeq] at hdata
  letI := (s2v_l1b_functionFieldPullback p.left).hom.toAlgebra
  haveI : Module.Finite Z.left.functionField Y.left.functionField := hdata.1
  haveI : IsGalois Z.left.functionField Y.left.functionField := hdata.2.1
  let g := e.symm (Multiplicative.ofAdd (1 : ZMod S.m))
  let ρ := SupplierTower.s2v_l1b_divisor_original_action S Y a ha1 hamul
  haveI : IsIso (a g) := inferInstanceAs (IsIso (ρ g).asIso.hom)
  haveI : IsIso (a g).left := inferInstance
  obtain ⟨τA, hτA⟩ := s2v_l1b_cover_field_algEquiv p.left (a g).left
    (congrArg Over.Hom.left (hp g))
  have hsquare : Spec.map (CommRingCat.ofHom τA.toRingHom) ≫
      Y.left.fromSpecStalk (genericPoint Y.left) =
      Y.left.fromSpecStalk (genericPoint Y.left) ≫ (a g).left := by
    rw [show CommRingCat.ofHom τA.toRingHom = s2v_l1b_functionFieldPullback (a g).left from
      congrArg CommRingCat.ofHom hτA]
    exact s2v_l1b_functionFieldPullback_generic_square (a g).left
  let E := Y.left.functionField
  let F := Z.left.functionField
  let embed : (E ≃ₐ[F] E) →* End E :=
    { toFun := fun u => End.of (CommRingCat.ofHom u.toRingHom)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hemb : Function.Injective embed := by
    intro u v huv
    apply AlgEquiv.ext
    intro z
    exact congrArg (fun k : End E => k.asHom z) huv
  let deck : (S.H ⧸ S.χ.ker) →* End Y :=
    { toFun := fun u => End.of (a u)
      map_one' := End.ext ha1
      map_mul' := fun u v => End.ext (hamul u v) }
  have hdeck : Function.Injective deck := by
    intro u v huv
    exact hinj (congrArg End.asHom huv)
  have hforget : orderOf (End.of (a g).left) = orderOf (End.of (a g)) := by
    apply orderOf_injective ((Over.forget _).mapEnd Y) _ (End.of (a g))
    intro u v huv
    apply End.ext
    apply Over.OverMorphism.ext
    exact congrArg End.asHom huv
  have hgorder : orderOf g = S.m := by
    rw [← e.orderOf_eq, show e g = Multiplicative.ofAdd (1 : ZMod S.m) from e.apply_symm_apply _,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have horder : orderOf τA = S.m :=
    (orderOf_injective embed hemb τA).symm.trans
      ((s2v_l1b_generic_order_eq Y.hom (embed τA) (End.of (a g).left)
        (Over.w (a g)) hsquare).trans
          (hforget.trans ((orderOf_injective deck hdeck g).trans hgorder)))
  let cZ : CommRingCat.of ℂ ⟶ Z.left.functionField :=
    (Scheme.ΓSpecIso ↧ℂ).inv ≫ Z.hom.appTop ≫ Z.left.germToFunctionField ⊤
  let cY : CommRingCat.of ℂ ⟶ Y.left.functionField :=
    (Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫ Y.left.germToFunctionField ⊤
  let ζ := Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))
  have hζ : IsPrimitiveRoot (cZ.hom ζ) (Module.finrank F E) := by
    rw [hdata.2.2.2]
    exact (s2v_l1b_signed_character_primitive S.m (NeZero.ne S.m) s hs).map_of_injective
      cZ.hom.injective
  obtain ⟨u, hu, hueigen, hupow, _⟩ := s2v_l1b_rotation_degree_order_character_generator τA
    (horder.trans hdata.2.2.2.symm) hζ
  obtain ⟨v, hv⟩ := hupow
  have hconst : cZ ≫ s2v_l1b_functionFieldPullback p.left = cY := by
    apply s2v_l1b_generic_constants Z Y _
    rw [s2v_l1b_functionFieldPullback_generic_square, Category.assoc, Over.w p]
  have hscalar : algebraMap F E (cZ.hom ζ) = cY.hom ζ :=
    congrArg (fun f : CommRingCat.of ℂ ⟶ E => f.hom ζ) hconst
  refine ⟨κ, τA.toRingEquiv, u, v, hκ, hsquare, hu, ?_, ?_⟩
  · rw [hκeq, ← hdata.2.2.2]
    exact hv.symm
  · change τA u = cY.hom ζ * u
    rw [hueigen, Algebra.smul_def, hscalar]

end L1bOriginalGenerator

end HodgeLean.Foundations.Program.SupplierTower
