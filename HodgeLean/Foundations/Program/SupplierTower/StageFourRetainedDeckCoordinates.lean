module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.RamifiedNormalization.StageFour.Defs
public import HodgeLean.Foundations.Library.AlgebraicGeometry.RamifiedNormalization.StageFour.RegularPairDeckCoordinates
public import HodgeLean.Foundations.Library.AlgebraicGeometry.RamifiedNormalization.StageFour.OriginalGenericFieldSymmetry
public import HodgeLean.Foundations.Library.AlgebraicGeometry.RamifiedNormalization.StageFour.AffineOpenFieldFactor
public import HodgeLean.Foundations.Library.AlgebraicGeometry.RamifiedNormalization.StageThree.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import HodgeLean.Foundations.Program.SchoenCycleStep1AffineAction
public import HodgeLean.Foundations.Program.SchoenTowerI2aGenericFieldFactor
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerCancellation
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerInitial
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerCyclicDegree
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerL1bKummerBranchValuations
public import HodgeLean.Foundations.Program.SupplierTower.StageFourRegularWeightedEtale
public import HodgeLean.Foundations.Program.SupplierTower.StageThreeRetainedDeckField
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerN2bSelectedInstances

/-! # Supplier-chart retype of the stage-four retained deck coordinates
Group-generic copies, over `S : SupplierChartData G`, of
`AlgebraicGeometry.RamifiedNormalization.StageFour.regular_original_etale_equation`
(`StageFour/OriginalEtaleEquation.lean`) and
`AlgebraicGeometry.RamifiedNormalization.StageFour.retained_component_coordinates_with_order`
(`StageFour/RetainedDeckCoordinates.lean`). The proofs are the originals with the substitutions
(`g32p_exponents S ↦ supplier_chart_exponents S`,
`s2_action/s2_delta ↦ supplierChart_s2_action/ supplierChart_s2_delta`, `MulAction g32p_G ↦ MulAction G`, the
G32-typed suppliers ↦ their generic copies `SupplierTower.s2v_l1b_kummer_cyclic_degree`,
`SupplierTower.s2v_l1b_kummer_branch_valuations`, `SupplierTower.regular_weighted_etale_factorization`,
`SupplierTower.retained_deck_field_comparison` and `SupplierTower.s2v_n2b_selected_instances` (X3a)). `∞` is
spelled `OnePoint.infty`. L4b retype unit N13; the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.RamifiedNormalization AlgebraicGeometry.RamifiedNormalization.StageFour
open HodgeLean.Adapters HodgeLean.Foundations.Program
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

/-- Original etale equation at a retained blowup stage: around a point on exactly the two selected branch transforms
`D_{2i}, D_{2i+1}`, the function field of `W₀` is generated over the stage by one element `t` with
`t^m = ε u^α v^(m-α)`, where `u, v` are local equations of the two transforms and part of an etale coordinate system.
Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.2 and 2.4, printed pp. 13–15 (citation not checked against the
text); Esnault–Viehweg, Lectures on Vanishing Theorems (1992), §3 (citation not checked against the text). Generic
retype of `AlgebraicGeometry.RamifiedNormalization.StageFour.regular_original_etale_equation` over a supplier chart
`S : SupplierChartData G` of any finite group (L4b retype unit N13). -/
theorem regular_original_etale_equation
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
    [instChart : ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [instManifold : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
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
    ∃ (U : (B i.castSucc).left.affineOpens)
      (hU : ⊤ ≤ (η i.castSucc) ⁻¹ᵁ U.1)
      (u v : Γ((B i.castSucc).left, U))
      (ε : Γ((B i.castSucc).left, U)ˣ) (t : W₀.left.functionField),
      x.left (IsLocalRing.closedPoint ℂ) ∈ U.1 ∧
      (D i.castSucc ⟨2 * i.val, by omega⟩).ideal U = Ideal.span {u} ∧
      (D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = Ideal.span {v} ∧
      let φ := ((η i.castSucc).appLE U.1 ⊤ hU ≫
        (Scheme.ΓSpecIso W₀.left.functionField).hom).hom
      let α := (supplier_chart_exponents S)[σ ⟨2 * i.val, by omega⟩]
      φ u ≠ 0 ∧ φ v ≠ 0 ∧ t ≠ 0 ∧
      Subfield.closure (Set.range φ ∪ {t}) = ⊤ ∧
      t ^ S.m = φ ε * φ u ^ α * φ v ^ (S.m - α) ∧
      IsRegular v ∧ IsRegular (Ideal.Quotient.mk (Ideal.span {v}) u) ∧
      IsRegular u ∧ IsRegular (Ideal.Quotient.mk (Ideal.span {u}) v) ∧
      ∃ (z : Fin (h + 1) → Γ((B i.castSucc).left, U)) (a₀ a₁ : Fin (h + 1)),
        a₀ ≠ a₁ ∧ u = z a₀ ∧ v = z a₁ ∧
        (MvPolynomial.eval₂Hom ((B i.castSucc).hom.appLE ⊤ U.1 le_top).hom z).Etale := by
  obtain ⟨κ, hκ, hfield⟩ := SupplierTower.s2v_l1b_kummer_cyclic_degree S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i x hx₁ hx₂ havoid
  obtain ⟨U₀, hxU₀, hbranchLocal⟩ :=
    SupplierTower.s2v_l1b_kummer_branch_valuations S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i x hx₁ hx₂ havoid κ hκ hfield
  obtain ⟨U, hηU, u, v, δ, c, g, eE, hxU, hc, hb, hu, hv, hg, heE,
    hvreg, hureg, hureg', hvreg', hU, hE, hfactors, hetale⟩ :=
    SupplierTower.regular_weighted_etale_factorization S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i x hx₁ hx₂ havoid U₀ hxU₀
  let ρ := ((η i.castSucc).appLE U.1 ⊤ hηU ≫
    (Scheme.ΓSpecIso W₀.left.functionField).hom).hom
  obtain ⟨t₀, ε₀, hne, hgen, heq⟩ := hbranchLocal U hU hxU hηU c hc hb g hg
  obtain ⟨t, ht, htgen, hteq, hrel⟩ := s2v_l1b_div_generator_data ρ g
    (fun j => (supplier_chart_exponents S)[σ j]) eE ε₀ δ u v S.m
    ((supplier_chart_exponents S)[σ ⟨2 * i.val, by omega⟩]) t₀ hE hne hgen heq hfactors

  let ε := ε₀ * δ
  have hu0 : ρ u ≠ 0 := by
    intro he
    have heq := hteq
    rw [he, zero_pow (by have := (hexp (σ ⟨2 * i.val, by omega⟩)).1; omega),
      mul_zero, zero_mul] at heq
    exact (pow_ne_zero S.m ht) heq
  have hv0 : ρ v ≠ 0 := by
    intro he
    have heq := hteq
    rw [he, zero_pow (by have := (hexp (σ ⟨2 * i.val, by omega⟩)).2; omega),
      mul_zero] at heq
    exact (pow_ne_zero S.m ht) heq
  exact ⟨U, hηU, u, v, ε, t, hxU, hu, hv, hu0, hv0, ht, htgen, hteq,
    hvreg, hureg, hureg', hvreg', hetale⟩


/-- Retained component coordinates with order: over a point on exactly the two selected branch transforms, the covering
slice of the next blowup stage is a disjoint union of `gcd(m, α)` projective lines permuted cyclically by the deck
transformation, which acts by `z ↦ c z` with `c^m = 1`, has order `m` on the slice, and projects to the exceptional line
by the component model `projection m α c`. Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.4–2.5, printed pp. 14–15
(citation not checked against the text); Barth–Hulek–Peters–Van de Ven, Compact Complex Surfaces, 2nd ed. (2004), §III.5
(citation not checked against the text); Esnault–Viehweg, Lectures on Vanishing Theorems (1992), §3 (citation not
checked against the text). Generic retype of
`AlgebraicGeometry.RamifiedNormalization.StageFour.retained_component_coordinates_with_order` over a supplier chart
`S : SupplierChartData G` of any finite group (L4b retype unit N13). -/
theorem retained_component_coordinates_with_order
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
    [instChart : ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [instManifold : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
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
    let α := (supplier_chart_exponents S)[σ ⟨2 * i.val, by omega⟩]
    let β := s2b_normalizationMap (B i.succ) (η i.succ)
    let F := coveringSlice β (b i) x
    let E := exceptionalSlice (b i) x
    let P := sliceProjection β (b i) x
    let A := pullback.fst (b i) x
    ∃ (j : ZMod (Nat.gcd S.m α) → (projectiveLine ⟶ F))
      (vE : ComplexPoint E ≃ₜ OnePoint ℂ) (c : ℂ) (hc : c ≠ 0),
      c ^ S.m = 1 ∧
      (∀ l, IsClosedImmersion (j l).left) ∧
      (∀ z : ComplexPoint F, ∃! l, z ∈ Set.range (Point.map (j l))) ∧
      (∀ l z, Point.map (sliceDeck β (b i) x (d i.succ) (hd i.succ))
          (Point.map (j l) (lineCoordinate.symm z)) =
        Point.map (j (l + 1)) (lineCoordinate.symm
          ((Homeomorph.onePointCongr (Homeomorph.mulLeft₀ c hc)) z))) ∧
      (∀ l z, vE (Point.map P (Point.map (j l) (lineCoordinate.symm z))) =
        projection S.m α c (l, z)) ∧
      (∀ z, ((Point.map A z).left (IsLocalRing.closedPoint ℂ) ∈
        (D i.succ ⟨2 * i.val, by omega⟩).support ↔ vE z = ((0 : ℂ) : OnePoint ℂ))) ∧
      (∀ z, ((Point.map A z).left (IsLocalRing.closedPoint ℂ) ∈
        (D i.succ ⟨2 * i.val + 1, by omega⟩).support ↔ vE z = (OnePoint.infty : OnePoint ℂ))) ∧
      orderOf (End.of (sliceDeck β (b i) x (d i.succ) (hd i.succ))) = S.m := by
  haveI : ∀ j, IsDominant (η j) := s2v_l1b_original_tower_generic_dominant
    p₀ hpsurj (h + 1) q₀ γ hγsurj β₀ hβ₀ B e₀ b
    (fun j => D j.castSucc ⟨2 * j.val, by omega⟩ ⊔
      D j.castSucc ⟨2 * j.val + 1, by omega⟩)
    hcartier hblowup η hη₀ hη
  obtain ⟨κ, hκ, hfield⟩ := SupplierTower.s2v_l1b_kummer_cyclic_degree S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i x hx₁ hx₂ havoid
  obtain ⟨U, hηU, u, v, ε, t, hxU, hu, hv, hu0, hv0, ht, htgen, hteq,
    hvreg, hureg, hureg', hvreg', z, a₀, a₁, ha, hza, hzb, hzet⟩ :=
    SupplierTower.regular_original_etale_equation S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i x hx₁ hx₂ havoid
  let φ₀ := ((η i.castSucc).appLE U.1 ⊤ hηU ≫
    (Scheme.ΓSpecIso W₀.left.functionField).hom).hom
  let α := (supplier_chart_exponents S)[σ ⟨2 * i.val, by omega⟩]
  have hm : 0 < S.m := by have := S.three_le; omega
  have hα : α ≤ S.m := Nat.le_of_lt (hexp (σ ⟨2 * i.val, by omega⟩)).2
  have hηbase : η i.succ ≫ (b i).left = Spec.map (CommRingCat.ofHom φ₀) ≫ U.2.fromSpec := by
    rw [hη]
    exact (affine_open_field_factor (η i.castSucc) U hηU).symm
  letI := s2e_step1_sectionAlgebra (B i.castSucc) U.1
  haveI : Nonempty U.1 := ⟨⟨x.left (IsLocalRing.closedPoint ℂ), hxU⟩⟩
  have hφ : κ.hom.comp (algebraMap Γ((B i.castSucc).left, U) (B i.castSucc).left.functionField) = φ₀ :=
    s2v_i2a_generic_field_coefficients (B i.castSucc).left (η i.castSucc) κ.hom hκ U.1 hηU
  obtain ⟨hproj, hfinite⟩ := SupplierTower.s2v_n2b_selected_instances S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i
  haveI := hproj
  haveI := hfinite
  obtain ⟨σF, hσorder, hσinit, hσN, _⟩ :=
    SupplierTower.retained_deck_field_comparison S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i
  have hσbase : Spec.map (CommRingCat.ofHom σF.toRingHom) ≫ η i.castSucc = η i.castSucc := by
    rw [← Scheme.Hom.toNormalization_fromNormalization (η i.castSucc), ← Category.assoc,
      hσN, Category.assoc]
    have hh := congrArg (fun f => f.left) (hd i.castSucc)
    change (d i.castSucc).left ≫ (η i.castSucc).fromNormalization = (η i.castSucc).fromNormalization at hh
    rw [hh]
  obtain ⟨δ, hδ, hδorder⟩ := original_generic_field_symmetry
    (B i.castSucc).left (η i.castSucc) κ.hom hκ σF hσbase
  dsimp only
  rw [htransform i ⟨2 * i.val, by omega⟩, htransform i ⟨2 * i.val + 1, by omega⟩]
  exact regular_pair_binomial_deck_coordinates (B i.castSucc) (B i.succ) (b i)
    (D i.castSucc ⟨2 * i.val, by omega⟩) (D i.castSucc ⟨2 * i.val + 1, by omega⟩)
    (hcartier i) (hblowup i) (η i.succ) U u v hu hv hvreg hureg hureg' hvreg'
    φ₀ κ.hom hφ hηbase S.m α hm hα hfield δ (hδorder.trans hσorder) (d i.succ) (hd i.succ) (by simpa only [hδ] using hσN i.succ)
    (horder i.succ) ε t hu0 hv0 ht htgen hteq
    (h + 1) z a₀ a₁ ha hza hzb hzet x hxU hx₁ hx₂

end HodgeLean.Foundations.Program.SupplierTower
