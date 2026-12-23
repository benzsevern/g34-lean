module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTowerGeometryDefs
public import HodgeLean.Foundations.Program.SchoenTowerInertiaSuppliers
public import HodgeLean.Foundations.Program.SchoenTowerN1bcHelpers
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerFinite
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerInitial
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerGeneratorQuotient
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerTowerDegree
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerFullOrbits
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerFullOrbitsL4b
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerSumZeroOrbits
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bDivisorProductActionL4b2

/-! # Supplier-chart retype of `s2v_l1b_kummer_cyclic_degree`
Group-generic copy, over `S : SupplierChartData G`, of `s2v_l1b_kummer_cyclic_degree`
(`HodgeLean.Foundations.Program.SchoenTowerL1bKummerSplit`, body `s2v_l1b_kummer_cyclic_degree_aux` in
`SchoenTowerL1bKummerSplitProofs`), which is stated over `g32p_Supplier`. The proof is the original with the
supplier retyped, using the copies of units T5, T6, T9 and T11 for the G32-typed
suppliers; the original is unchanged and is not imported.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The retained Kummer cyclic degree data.
Source: Schoen (1988), Lemmas 2.2 and 2.5, printed pp. 13 and 15. -/
theorem s2v_l1b_kummer_cyclic_degree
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
    (i : Fin r)
    (x : ComplexPoint (B i.castSucc))
    (hx₁ : x.left (IsLocalRing.closedPoint ℂ) ∈
      (D i.castSucc ⟨2 * i.val, by omega⟩).support)
    (hx₂ : x.left (IsLocalRing.closedPoint ℂ) ∈
      (D i.castSucc ⟨2 * i.val + 1, by omega⟩).support)
    (havoid : ∀ t : Fin (2 * r), t.val ≠ 2 * i.val → t.val ≠ 2 * i.val + 1 →
      x.left (IsLocalRing.closedPoint ℂ) ∉ (D i.castSucc t).support) :
    ∃ κ : (B i.castSucc).left.functionField ⟶ W₀.left.functionField,
      Spec.map κ ≫ (B i.castSucc).left.fromSpecStalk
        (genericPoint (B i.castSucc).left) = η i.castSucc ∧
      (letI := κ.hom.toAlgebra
       Module.Finite (B i.castSucc).left.functionField W₀.left.functionField ∧
       IsGalois (B i.castSucc).left.functionField W₀.left.functionField ∧
       IsCyclic (W₀.left.functionField ≃ₐ[(B i.castSucc).left.functionField]
         W₀.left.functionField) ∧
       Module.finrank (B i.castSucc).left.functionField W₀.left.functionField = S.m) := by
  obtain ⟨κ₀, _, hκ₀, hfinite⟩ := s2v_l1b_original_finite_field_embedding
    p₀ hpsurj (h + 1) q₀ γ hγsurj β₀ hβ₀
  have hdata : letI := κ₀.hom.toAlgebra
      IsGalois B₀.left.functionField W₀.left.functionField ∧
      IsCyclic (W₀.left.functionField ≃ₐ[B₀.left.functionField] W₀.left.functionField) ∧
      Module.finrank B₀.left.functionField W₀.left.functionField = S.m := by
    haveI : IsDominant β₀.left := n1bc_dominant_of_points_surjective β₀
      (n1bc_originalCover_points_surjective p₀ hpsurj (h + 1) q₀ γ hγsurj β₀ hβ₀)
    have hκeq : κ₀ = s2v_l1b_functionFieldPullback β₀.left := by
      apply Spec.map_injective
      apply (cancel_mono (B₀.left.fromSpecStalk (genericPoint B₀.left))).mp
      rw [hκ₀, s2v_l1b_functionFieldPullback_generic_square]
    rw [hκeq]
    haveI : Epi q₀ := by
      constructor
      intro T f g hfg
      have hi : ∀ v τ, ∑ j, v j = 0 →
          supplierChart_s2_action S Y a e (h + 1) v τ ≫ (q₀ ≫ f) = q₀ ≫ f := by
        intro v τ hv
        rw [← Category.assoc, hqinv v τ hv]
      exact (hq T (q₀ ≫ f) hi).unique rfl hfg.symm
    haveI : IsFinite (q₀ ≫ β₀).left := by
      change IsFinite (q₀.left ≫ β₀.left)
      infer_instance
    have hfull := s2v_l1b_full_coordinate_categorical_quotient S Y Z B₀ a e ha1 hamul
      p₀ hp₀ hpsurj hporbit (h + 1) γ hγsurj hγinv hγ (q₀ ≫ β₀) hβ₀
    have hcat := s2v_l1b_residual_categorical_quotient S Y W₀ B₀ a e ha1 hamul
      (h + 1) hh q₀ β₀ d₀ hqinv hgenerator hfull
    have horbits := s2v_l1b_sum_zero_point_orbits S Y W₀ a e ha1 hamul
      (h + 1) q₀ hqinv hq
    have hord := s2v_l1b_residual_order_of_orbits S Y W₀ a e ha1 hamul hinj
      (h + 1) hh q₀ d₀ hgenerator horbits (by have := S.three_le; omega)
    have hd₀pow : End.of d₀ ^ S.m = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one (End.of d₀)
    haveI : IsIso d₀ := (isUnit_iff_isIso (End.of d₀)).mp
      (IsUnit.of_pow_eq_one hd₀pow (NeZero.ne S.m))
    obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
      (x := genericPoint B₀.left) (U := ⊤) trivial
    letI : Nonempty U := ⟨⟨genericPoint B₀.left, hxU⟩⟩
    obtain ⟨_, hgal, hcyc, hdegree⟩ :=
      s2v_l1b_generator_quotient_degree W₀ B₀ β₀ d₀ hd₀ hcat ⟨U, hU⟩
    exact ⟨hgal, hcyc, hdegree.trans hord⟩
  exact s2v_l1b_original_tower_cyclic_degree
    p₀ hpsurj (h + 1) q₀ γ hγsurj β₀ hβ₀ B e₀ b
    (fun j => D j.castSucc ⟨2 * j.val, by omega⟩ ⊔
      D j.castSucc ⟨2 * j.val + 1, by omega⟩)
    hcartier hblowup η hη₀ hη κ₀ hκ₀ S.m
      ⟨hfinite, hdata⟩ i.castSucc

end HodgeLean.Foundations.Program.SupplierTower
