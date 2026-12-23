module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTowerL1bDeckPowers
public import HodgeLean.Foundations.Program.SchoenTowerL1bDeckGeneric
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerFullOrbits
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerSumZeroOrbits
public import HodgeLean.Foundations.Library.AlgebraicGeometry.RamifiedNormalization.StageThree.Proofs

/-! # Supplier-chart retype of the retained deck field comparison (L4b retype unit N5)
Group-generic copies, over `S : SupplierChartData G`, of `s2v_l1b_original_deck_field_symmetry`
(`HodgeLean.Foundations.Program.SchoenTowerL1bDeckOriginal`) and
`AlgebraicGeometry.RamifiedNormalization.StageThree.retained_deck_field_comparison` (`StageThree.Basic`, body
`retained_deck_field_comparison_aux` in `StageThree.Proofs`), which are stated over `g32p_Supplier`. The proofs are the
originals with the supplier retyped; the originals are unchanged. The bodies
call the generic copies of units T5 and T6 and the generic helpers `s2v_l1b_finite_order_transport_isIso`,
`s2v_l1b_generic_deck_tower` and `StageThree.deck_restriction_aux`.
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
open AlgebraicGeometry.RamifiedNormalization.StageThree (fieldCoeff restrictedFieldPoint restrictedDeck deck_restriction_aux)
open AlgebraicGeometry.RamifiedNormalization (normalizedChart)

/-- The retained residual generator gives an original generic-field symmetry of full order.
Source: Schoen (1988), §1, p. 5, the residual cyclic action. -/
theorem s2v_l1b_original_deck_field_symmetry
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    [IsIntegral W.left] [IsSeparated W.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a)
    (n : ℕ) (hn : 0 < n) [IsProjective (g3_power Y n).hom]
    (q : g3_power Y n ⟶ W) (d : W ⟶ W) [IsIso d]
    (hinv : ∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
      ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v τ ≫ q = q)
    (hcat : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
        ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v τ ≫ f = f) →
      ∃! u : W ⟶ T, q ≫ u = f)
    (hgen : q ≫ d = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hn 1) 1 ≫ q) :
    ∃ φ : W.left.functionField ≃+* W.left.functionField,
      (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        W.left.fromSpecStalk (genericPoint W.left) =
        W.left.fromSpecStalk (genericPoint W.left) ≫ d.left) ∧
      orderOf φ = S.m := by
  haveI : Epi q := by
    constructor
    intro T f g hfg
    have hi : ∀ v τ, ∑ j, v j = 0 →
        supplierChart_s2_action S Y a e n v τ ≫ (q ≫ f) = q ≫ f := by
      intro v τ hv
      rw [← Category.assoc, hinv v τ hv]
    exact (hcat T (q ≫ f) hi).unique rfl hfg.symm
  have horbits := SupplierTower.s2v_l1b_sum_zero_point_orbits S Y W a e ha1 hamul n q hinv hcat
  have hord := SupplierTower.s2v_l1b_residual_order_of_orbits S Y W a e ha1 hamul hinj
    n hn q d hgen horbits (by have := S.three_le; omega)
  haveI := s2v_l1b_functionFieldPullback_isIso d.left
  let φ := (asIso (s2v_l1b_functionFieldPullback d.left)).commRingCatIsoToRingEquiv
  have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      W.left.fromSpecStalk (genericPoint W.left) =
      W.left.fromSpecStalk (genericPoint W.left) ≫ d.left :=
    s2v_l1b_functionFieldPullback_generic_square d.left
  have hforget : orderOf (End.of d.left) = orderOf (End.of d) := by
    apply orderOf_injective ((Over.forget _).mapEnd W) _ (End.of d)
    intro u v huv
    apply End.ext
    apply Over.OverMorphism.ext
    exact congrArg End.asHom huv
  exact ⟨φ, hφ, (s2v_l1b_deck_generic_order W.left _ W.hom d.left (Over.w d) φ hφ).trans
    (hforget.trans hord)⟩

set_option Elab.async false in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The retained deck generator acts on the generic field with full order, compatibly with every stage of the
normalized tower and with each affine normalized chart of the successor stage.
Source: Schoen (1988), Lemma 2.5, printed p. 15; Esnault–Viehweg, §3. -/
theorem retained_deck_field_comparison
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
 :
    ∃ σ : W₀.left.functionField ≃+* W₀.left.functionField,
      orderOf σ = S.m ∧
      (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        W₀.left.fromSpecStalk (genericPoint W₀.left) =
        W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ d₀.left) ∧
      (∀ s, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (η s).toNormalization =
        (η s).toNormalization ≫ (d s).left) ∧
      ∀ (V : (B i.succ).left.affineOpens)
        (ηV : Spec W₀.left.functionField ⟶ V.1.toScheme)
        (hηV : ηV ≫ V.1.ι = η i.succ)
        (E : pullback (η i.succ).fromNormalization V.1.ι ≅
          Spec ↧(normalizedChart (fieldCoeff ηV))),
        restrictedFieldPoint (η i.succ) V.1.ι ηV hηV ≫ E.hom =
          Spec.map (CommRingCat.ofHom (normalizedChart (fieldCoeff ηV)).subtype) →
        ∃ ρ : normalizedChart (fieldCoeff ηV) ≃+* normalizedChart (fieldCoeff ηV),
          (∀ a, (ρ a : W₀.left.functionField) = σ (a : W₀.left.functionField)) ∧
          restrictedDeck (η i.succ).fromNormalization (d i.succ).left (congrArg (fun f => f.left) (hd i.succ)) V.1.ι ≫ E.hom =
            E.hom ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom) := by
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
  have hn : ∀ j, Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (η j).toNormalization =
      (η j).toNormalization ≫ (d j).left := fun j =>
    s2v_l1b_generic_deck_tower
      (fun j => s2b_normalizationOver (B j) (η j)) w W₀
      (fun j => (η j).toNormalization) hw d hdw eW d₀ hdinit hgeneric
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) hφ j
  refine ⟨φ, hord, hφ, hn, ?_⟩
  intro V ηV hηV E hE
  exact (deck_restriction_aux (η i.succ) V.1.ι ηV hηV (d i.succ).left
    (congrArg Over.Hom.left (hd i.succ)) φ (hn i.succ) E hE).2

end HodgeLean.Foundations.Program.SupplierTower
