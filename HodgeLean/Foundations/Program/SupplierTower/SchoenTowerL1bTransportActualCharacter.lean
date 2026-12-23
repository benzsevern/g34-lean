module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.StageThreeRetainedDeckField
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerAction
public import HodgeLean.Foundations.Program.SchoenTowerL1bDeckGeneric
public import HodgeLean.Foundations.Program.SchoenTowerL1bTransportCharacterRoot
public import HodgeLean.Foundations.Program.SchoenTowerL1bRotationStalkCharacter
public import HodgeLean.Foundations.Program.SchoenTowerL1bTransportConstants
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalMaps
public import HodgeLean.Foundations.Program.SchoenCycleFixedStalkAction
public import HodgeLean.Foundations.Program.SchoenTowerGeometryDefs
public import HodgeLean.Foundations.Program.SchoenTowerDefs
public import HodgeLean.Foundations.Program.SchoenCycleGeometryDefs
public import HodgeLean.Foundations.Program.HurwitzPrymDefs
public import HodgeLean.Foundations.Program.RiemannSurfaceQuotientDefs
public import HodgeLean.Foundations.Library.Curves.CurvePoints

/-! # Supplier-chart retype of the transport actual character (L4b retype unit N6)
Group-generic copy, over `S : SupplierChartData G`, of `s2v_l1b_transport_actual_character`
(`HodgeLean.Foundations.Program.SchoenTowerL1bTransportSplit`, body `s2v_l1b_transport_actual_character_aux` in
`SchoenTowerL1bTransportSplitProofs`), which is stated over `g32p_Supplier`. The proof is the original with the
supplier retyped; the original is unchanged. The body calls the unit N5 copy
`SupplierTower.s2v_l1b_original_deck_field_symmetry` and the generic helpers `s2v_l1b_finite_order_transport_isIso`,
`s2v_l1b_generic_deck_tower`, `s2v_l1b_signed_character_primitive`, `s2v_l1b_rotation_stalk_character` and
`s2v_l1b_generic_constants`.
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

/-- The retained action selects one generating eigenfunction with the shared sign.
Source: Schoen (1988), Lemmas 2.2 and 2.5, printed pp. 13 and 15. -/
theorem s2v_l1b_transport_actual_character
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
      x.left (IsLocalRing.closedPoint ℂ) ∉ (D i.castSucc t).support)
    (κ : (B i.castSucc).left.functionField ⟶ W₀.left.functionField)
    (hκ : Spec.map κ ≫ (B i.castSucc).left.fromSpecStalk
        (genericPoint (B i.castSucc).left) = η i.castSucc)
    (hfield : letI := κ.hom.toAlgebra
       Module.Finite (B i.castSucc).left.functionField W₀.left.functionField ∧
       IsGalois (B i.castSucc).left.functionField W₀.left.functionField ∧
       IsCyclic (W₀.left.functionField ≃ₐ[(B i.castSucc).left.functionField]
         W₀.left.functionField) ∧
       Module.finrank (B i.castSucc).left.functionField W₀.left.functionField = S.m)
    (R : Type) [CommRing R]
    (eR : R ≃+* (B i.castSucc).left.presheaf.stalk (x.left (IsLocalRing.closedPoint ℂ)))
    [IsDomain R] [UniqueFactorizationMonoid R]
    (V : (B i.castSucc).left.affineOpens)
    (hxV : x.left (IsLocalRing.closedPoint ℂ) ∈ V.1)
    (cV : ∀ j : Fin (i.val + 1), B i.castSucc ⟶ B ⟨j.val, by omega⟩)
    (gV : Fin (2 * r) → Γ((B i.castSucc).left, V))
    (hcV : cV (Fin.last i.val) = 𝟙 (B i.castSucc))
    (hbV : ∀ j : Fin i.val, cV j.succ ≫ b ⟨j.val, by omega⟩ = cV j.castSucc)
    (hgV : ∀ j, ((s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ j))))).comap
      (cV 0 ≫ e₀.hom).left).ideal V = Ideal.span {gV j})
    (hfne : ∀ j, eR.symm (((B i.castSucc).left.presheaf.germ V.1
      (x.left (IsLocalRing.closedPoint ℂ)) hxV).hom (gV j)) ≠ 0)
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
    (U : (B i.castSucc).left.affineOpens) (hn : 2 ≤ h + 1)
    (z : Fin (h + 1) → Γ((B i.castSucc).left, U))
    (hxU : x.left (IsLocalRing.closedPoint ℂ) ∈ U.1)
    (hEt : (MvPolynomial.eval₂Hom ((B i.castSucc).hom.appLE ⊤ U.1 le_top).hom z).Etale)
    (hz₀ : (D i.castSucc ⟨2 * i.val, by omega⟩).ideal U =
      Ideal.span {z ⟨0, by omega⟩})
    (hz₁ : (D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U =
      Ideal.span {z ⟨1, by omega⟩}) :
    let ρ := (s2v_l1b_kval_stalkMap (K := W₀.left.functionField) (B i.castSucc).left
      (x.left (IsLocalRing.closedPoint ℂ)) κ).comp eR.toRingHom
    let f := fun j => eR.symm (((B i.castSucc).left.presheaf.germ V.1
      (x.left (IsLocalRing.closedPoint ℂ)) hxV).hom (gV j))
    ∃ (t : W₀.left.functionField) (a₁ b₁ : R),
      a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ t ≠ 0 ∧
      Subfield.closure (Set.range ρ ∪ {t}) = ⊤ ∧
      t ^ S.m = ρ a₁ / ρ b₁ ∧
      ∃ τ : W₀.left.functionField ≃+* W₀.left.functionField,
        Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
            W₀.left.fromSpecStalk (genericPoint W₀.left) =
          W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ d₀.left ∧
      orderOf τ = S.m ∧
      (∀ v : R, τ (ρ v) = ρ v) ∧
      τ t = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ W₀.hom.appTop ≫ W₀.left.germToFunctionField ⊤).hom (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))) * t := by
  have hm : 0 < S.m := by have := S.three_le; omega
  haveI : ∀ j, IsIso (d j) := fun j =>
    (isUnit_iff_isIso (End.of (d j))).mp
      (IsUnit.of_pow_eq_one (horder j) (Nat.ne_of_gt hm))
  haveI : IsIso d₀ := s2v_l1b_finite_order_transport_isIso eW (d 0) d₀
    hdinit (Nat.ne_of_gt hm) (horder 0)
  obtain ⟨φ, hφ, hord⟩ := SupplierTower.s2v_l1b_original_deck_field_symmetry S Y W₀
    a e ha1 hamul hinj (h + 1) hh q₀ d₀ hqinv hq hgenerator
  haveI : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  haveI : ∀ j, IsIntegral (s2b_normalizationOver (B j) (η j)).left := fun j => by
    change IsIntegral (η j).normalization
    infer_instance
  haveI : ∀ j, IsDominant (d j).left := fun j => inferInstance
  have hnorm := s2v_l1b_generic_deck_tower
    (fun j => s2b_normalizationOver (B j) (η j)) w W₀
    (fun j => (η j).toNormalization) hw d hdw eW d₀ hdinit hgeneric
    (Spec.map (CommRingCat.ofHom φ.toRingHom)) hφ i.castSucc
  have hdleft : (d i.castSucc).left ≫ (η i.castSucc).fromNormalization =
      (η i.castSucc).fromNormalization := congrArg Over.Hom.left (hd i.castSucc)
  have hηfix : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ η i.castSucc =
      η i.castSucc := by
    have he := congrArg (fun f => f ≫ (η i.castSucc).fromNormalization) hnorm
    simpa only [Category.assoc, hdleft, Scheme.Hom.toNormalization_fromNormalization] using he
  letI := κ.hom.toAlgebra
  have hκfix : κ ≫ CommRingCat.ofHom φ.toRingHom = κ := by
    apply Spec.map_injective
    apply (cancel_mono ((B i.castSucc).left.fromSpecStalk
      (genericPoint (B i.castSucc).left))).mp
    rw [Spec.map_comp, Category.assoc, hκ, hηfix]
  have hcomm (v : (B i.castSucc).left.functionField) : φ (κ v) = κ v :=
    congrArg (fun f : (B i.castSucc).left.functionField ⟶ W₀.left.functionField => f v) hκfix
  let τ : W₀.left.functionField ≃ₐ[(B i.castSucc).left.functionField]
      W₀.left.functionField := { φ with commutes' := hcomm }
  have hτ : τ.toRingEquiv = φ := rfl
  have hτord : orderOf τ = S.m := by
    let emb : (W₀.left.functionField ≃ₐ[(B i.castSucc).left.functionField]
        W₀.left.functionField) →* (W₀.left.functionField ≃+* W₀.left.functionField) :=
      { toFun := AlgEquiv.toRingEquiv
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hemb : Function.Injective emb := fun u v huv => AlgEquiv.ext (fun z =>
      congrArg (fun f : W₀.left.functionField ≃+* W₀.left.functionField => f z) huv)
    exact (orderOf_injective emb hemb τ).symm.trans hord
  haveI : Nonempty (⊤ : (B i.castSucc).left.Opens) :=
    ⟨⟨Classical.arbitrary (B i.castSucc).left, trivial⟩⟩
  haveI : Nonempty (⊤ : W₀.left.Opens) := ⟨⟨Classical.arbitrary W₀.left, trivial⟩⟩
  let cB := ((Scheme.ΓSpecIso ↧ℂ).inv ≫ (B i.castSucc).hom.appTop ≫
    (B i.castSucc).left.germToFunctionField ⊤).hom
  let cW := ((Scheme.ΓSpecIso ↧ℂ).inv ≫ W₀.hom.appTop ≫
    W₀.left.germToFunctionField ⊤).hom
  let ξ := Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))
  have hprim : IsPrimitiveRoot (cB ξ) S.m :=
    (s2v_l1b_signed_character_primitive S.m hm.ne' s hs).map_of_injective cB.injective
  obtain ⟨t, a₁, b₁, ha, hb, ht, hgen, hpow, heigen⟩ :=
    s2v_l1b_rotation_stalk_character (K := W₀.left.functionField) (B i.castSucc)
      (x.left (IsLocalRing.closedPoint ℂ)) κ R eR S.m
      ⟨hfield.1, hfield.2.1, hfield.2.2.2⟩ τ hτord (cB ξ) hprim
  refine ⟨t, a₁, b₁, ha, hb, ht, hgen, hpow, φ, hφ, hord, ?_, ?_⟩
  · intro v
    rw [← hτ]
    exact hcomm _
  · have hc : κ (cB ξ) = cW ξ := by
      have hall : ∀ j, η j ≫ (B j).hom =
          W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ W₀.hom := by
        intro j
        induction j using Fin.induction with
        | zero =>
          have he := congrArg (fun f => f ≫ B₀.hom) hη₀
          simpa only [Category.assoc, Over.w e₀.hom, Over.w β₀] using he
        | succ j ih =>
          rw [← Over.w (b j), ← Category.assoc, hη j, ih]
      have hhbase := hall i.castSucc
      have he := s2v_l1b_generic_constants (B i.castSucc) W₀ κ
        (by rw [hκ]; exact hhbase)
      exact congrArg (fun f : CommRingCat.of ℂ ⟶ W₀.left.functionField => f ξ) he
    rw [← hτ]
    exact heigen.trans (congrArg (fun u => u * t) hc)

end HodgeLean.Foundations.Program.SupplierTower
