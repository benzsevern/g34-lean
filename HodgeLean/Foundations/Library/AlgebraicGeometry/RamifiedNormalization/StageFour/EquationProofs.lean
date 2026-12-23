module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.RamifiedNormalization.StageFour.Defs
public import HodgeLean.Foundations.Library.AlgebraicGeometry.RamifiedNormalization.StageFour.OriginalEquation
public import HodgeLean.Foundations.Library.AlgebraicGeometry.RamifiedNormalization.StageThree.Basic
public import HodgeLean.Foundations.Library.AlgebraicGeometry.RamifiedNormalization.StageFour.EquationHelpers
public import Mathlib.RingTheory.RingHom.Etale
public import HodgeLean.Foundations.Program.G32SupplierDefs
public import HodgeLean.Foundations.Program.G32AssemblyInterfaces

@[expose] public section

/-! # Retained cyclic-cover geometry, stage four -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits
open HodgeLean.Adapters HodgeLean.Foundations.Program
open scoped BigOperators Manifold ContDiff OnePoint
namespace AlgebraicGeometry.RamifiedNormalization.StageFour

/-- Source: Schoen (1988), Lemmas 2.4–2.5, printed pp. 14–15;
Barth–Hulek–Peters–Van de Ven, Compact Complex Surfaces, III.5;
Esnault–Viehweg, Lectures on Vanishing Theorems, section 3. -/
theorem retained_substituted_kummer_equation_aux
    (S : g32p_Supplier) (Y Z W₀ B₀ : Over (Spec ↧ℂ))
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
    (C : Type) [TopologicalSpace C] [MulAction g32p_G C]
    [ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
    (eY : rsq_Quot S.χ.ker C ≃ₜ ComplexPoint Y)
    (hpointAction : ∀ u y, Point.map (a u) (eY y) = eY (u • y))
    (r : ℕ) (σ : Fin (2 * r) ≃ Fin (g32p_exponents S).length)
    (y : Fin (g32p_exponents S).length → rsq_Quot S.χ.ker C)
    (rot : Fin (g32p_exponents S).length → S.H ⧸ S.χ.ker)
    (hrot : ∀ t, b4_IsRotGen ℂ (y t) (rot t) ∧
      e (rot t) = Multiplicative.ofAdd ((g32p_exponents S)[t] : ZMod S.m))
    (hy : Function.Injective (fun t => Point.map p₀ (eY (y t))))
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ t, Point.map p₀ (eY z) = Point.map p₀ (eY (y t)))
    (hexp : ∀ t : Fin (g32p_exponents S).length, 0 < (g32p_exponents S)[t] ∧ (g32p_exponents S)[t] < S.m)
    (hpair : ∀ i : Fin r,
      (g32p_exponents S)[σ ⟨2 * i.val, by omega⟩] +
      (g32p_exponents S)[σ ⟨2 * i.val + 1, by omega⟩] = S.m)
    (h : ℕ) (hh : 0 < h + 1)
    (q₀ : g3_power Y (h + 1) ⟶ W₀) [IsFinite q₀.left]
    (hqsurj : Function.Surjective (Point.map q₀))
    (hqinv : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
      ∑ t, v t = 0 → s2_action S Y a e (h + 1) v τ ≫ q₀ = q₀)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ T),
      (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
        ∑ t, v t = 0 → s2_action S Y a e (h + 1) v τ ≫ f = f) →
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
      s2_action S Y a e (h + 1) (s2_delta S (h + 1) hh 1) 1 ≫ q₀)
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
    ∃ (U : (B i.castSucc).left.affineOpens)
      (hU : ⊤ ≤ (η i.castSucc) ⁻¹ᵁ U.1)
      (u v : Γ((B i.castSucc).left, U))
      (ε : Γ((B i.castSucc).left, U)ˣ) (t : W₀.left.functionField),
      x.left (IsLocalRing.closedPoint ℂ) ∈ U.1 ∧
      (D i.castSucc ⟨2 * i.val, by omega⟩).ideal U = Ideal.span {u} ∧
      (D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = Ideal.span {v} ∧
      let φ := ((η i.castSucc).appLE U.1 ⊤ hU ≫
        (Scheme.ΓSpecIso W₀.left.functionField).hom).hom
      let α := (g32p_exponents S)[σ ⟨2 * i.val, by omega⟩]
      φ u ≠ 0 ∧ φ v ≠ 0 ∧ t ≠ 0 ∧
      Subfield.closure (Set.range φ ∪ {t}) = ⊤ ∧
      t ^ S.m = φ ε * φ u ^ α * φ v ^ (S.m - α) ∧
      dividedGenerator t (φ v) ^ S.m = φ ε * (φ u / φ v) ^ α ∧
      dividedGenerator t (φ u) ^ S.m = φ ε * (φ v / φ u) ^ (S.m - α) ∧
      ∃ (V₁ V₂ : (B i.succ).left.affineOpens)
        (h₁ : V₁.1 ≤ (b i).left ⁻¹ᵁ U.1)
        (h₂ : V₂.1 ≤ (b i).left ⁻¹ᵁ U.1)
        (s₁ : Γ((B i.succ).left, V₁)) (s₂ : Γ((B i.succ).left, V₂)),
        V₁.1 ⊔ V₂.1 = (b i).left ⁻¹ᵁ U.1 ∧
        ((b i).left.appLE U.1 V₁.1 h₁).hom u =
          s₁ * ((b i).left.appLE U.1 V₁.1 h₁).hom v ∧
        ((b i).left.appLE U.1 V₂.1 h₂).hom v =
          s₂ * ((b i).left.appLE U.1 V₂.1 h₂).hom u ∧
        ∀ V : (B i.succ).left.affineOpens, V = V₁ ∨ V = V₂ →
          ∃ (ηV : Spec W₀.left.functionField ⟶ V.1.toScheme)
            (hηV : ηV ≫ V.1.ι = η i.succ)
            (N : pullback (η i.succ).fromNormalization V.1.ι ≅
              Spec ↧(normalizedChart (StageThree.fieldCoeff ηV))),
            StageThree.restrictedFieldPoint (η i.succ) V.1.ι ηV hηV ≫ N.hom =
              Spec.map (CommRingCat.ofHom (normalizedChart (StageThree.fieldCoeff ηV)).subtype) ∧
            N.hom ≫ Spec.map (CommRingCat.ofHom (StageTwo.integralCoeff
              (StageThree.fieldCoeff ηV))) =
              pullback.snd (η i.succ).fromNormalization V.1.ι ≫ V.1.toScheme.toSpecΓ := by
  haveI : ∀ j, IsDominant (η j) := s2v_l1b_original_tower_generic_dominant
    p₀ hpsurj (h + 1) q₀ γ hγsurj β₀ hβ₀ B e₀ b
    (fun j => D j.castSucc ⟨2 * j.val, by omega⟩ ⊔
      D j.castSucc ⟨2 * j.val + 1, by omega⟩)
    hcartier hblowup η hη₀ hη
  obtain ⟨U, hηU, u, v, ε, t, hxU, hu, hv, hu0, hv0, ht, htgen, hteq,
    hvreg, hureg, hureg', hvreg'⟩ := regular_original_equation S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i x hx₁ hx₂ havoid
  have hI : (D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = Ideal.span {u, v} := by
    change (D i.castSucc ⟨2 * i.val, by omega⟩).ideal U ⊔
      (D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = _
    rw [hu, hv, ← Ideal.span_union, Set.singleton_union]
  have hcharts := regular_chart_restrictions (B i.castSucc) (B i.succ) (b i)
    (D i.castSucc ⟨2 * i.val, by omega⟩ ⊔ D i.castSucc ⟨2 * i.val + 1, by omega⟩)
    (hcartier i) (hblowup i) W₀.left.functionField (η i.succ) U u v hI
    (StageThree.branch_generator_not_isUnit _ U _ hxU hx₁ u hu)
    (StageThree.branch_generator_not_isUnit _ U _ hxU hx₂ v hv)
    hvreg hureg hureg' hvreg'
  have hdiv := divided_equations S.m ((g32p_exponents S)[σ ⟨2 * i.val, by omega⟩])
    (by have := S.three_le; omega)
    (Nat.le_of_lt (hexp (σ ⟨2 * i.val, by omega⟩)).2) _ t _ _ hu0 hv0 hteq
  exact ⟨U, hηU, u, v, ε, t, hxU, hu, hv, hu0, hv0, ht, htgen, hteq,
    hdiv.1, hdiv.2, hcharts⟩

example : dividedGenerator (12 : ℚ) 3 ^ 2 = (16 : ℚ) := by norm_num [dividedGenerator]

end AlgebraicGeometry.RamifiedNormalization.StageFour
