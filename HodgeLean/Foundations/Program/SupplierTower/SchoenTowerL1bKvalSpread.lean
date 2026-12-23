module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.RiemannSurfaceQuotientDefs
public import HodgeLean.Foundations.Program.HurwitzPrymDefs
public import HodgeLean.Foundations.Program.SchoenTowerGeometryDefs
public import HodgeLean.Foundations.Program.SchoenTowerDefs
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalMaps
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalSpread

/-! # Supplier-chart retype of the L1b stalk spreading step
Group-generic copy, over `S : SupplierChartData G` of any finite group `G`, of
`s2v_l1b_kval_spread` (wrapper `SchoenTowerL1bKvalSplit`, body `s2v_l1b_kval_spread_aux` in
`SchoenTowerL1bKvalSplitProofs`), with the body under the wrapper name.
Substitutions: `S : g32p_Supplier ↦ S : SupplierChartData G`,
`[MulAction g32p_G C] ↦ [MulAction G C]`, `g32p_exponents S ↦ supplier_chart_exponents S`,
`s2_action ↦ supplierChart_s2_action`, `s2_delta ↦ supplierChart_s2_delta`. The proof is the original's; the
original is unchanged. Retype unit N3 (supplement of the X1 note, row N3).
-/

@[expose] public section

noncomputable section
set_option linter.unusedVariables false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- A weighted equation in the actual stalk extends to affine neighborhoods with arbitrary generators.
Source: locality of regular sections and units; Schoen (1988), Lemma 2.5, printed p. 15. -/
theorem s2v_l1b_kval_spread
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
    (V : (B i.castSucc).left.affineOpens)
    (hxV : x.left (IsLocalRing.closedPoint ℂ) ∈ V.1)
    (cV : ∀ j : Fin (i.val + 1), B i.castSucc ⟶ B ⟨j.val, by omega⟩)
    (gV : Fin (2 * r) → Γ((B i.castSucc).left, V))
    (hcV : cV (Fin.last i.val) = 𝟙 (B i.castSucc))
    (hbV : ∀ j : Fin i.val, cV j.succ ≫ b ⟨j.val, by omega⟩ = cV j.castSucc)
    (hgV : ∀ j, ((s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ j))))).comap
        (cV 0 ≫ e₀.hom).left).ideal V = Ideal.span {gV j})
    (R : Type) [CommRing R]
    (eR : R ≃+* (B i.castSucc).left.presheaf.stalk (x.left (IsLocalRing.closedPoint ℂ)))
    (ρ : R →+* W₀.left.functionField) (f : Fin (2 * r) → R)
    (n : Fin (2 * r) → ℕ)
    (hρ : ρ = (s2v_l1b_kval_stalkMap (K := W₀.left.functionField) (B i.castSucc).left
      (x.left (IsLocalRing.closedPoint ℂ)) κ).comp eR.toRingHom)
    (hf : ∀ j, f j = eR.symm (((B i.castSucc).left.presheaf.germ V.1
      (x.left (IsLocalRing.closedPoint ℂ)) hxV).hom (gV j)))
    (hn : ∀ j, n j = (supplier_chart_exponents S).get (σ j))
    (t : W₀.left.functionField) (ε : Rˣ) (hne : t ≠ 0)
    (hgen : Subfield.closure (Set.range ρ ∪ {t}) = ⊤)
    (ht : t ^ S.m = ρ (ε : R) * ∏ j, ρ (f j) ^ n j) :
    ∃ U₀ : (B i.castSucc).left.Opens,
      x.left (IsLocalRing.closedPoint ℂ) ∈ U₀ ∧
      ∀ (U : (B i.castSucc).left.affineOpens)
        (hU : U.1 ≤ U₀) (hxU : x.left (IsLocalRing.closedPoint ℂ) ∈ U.1)
        (hηU : ⊤ ≤ (η i.castSucc) ⁻¹ᵁ U.1)
        (c : ∀ j : Fin (i.val + 1), B i.castSucc ⟶ B ⟨j.val, by omega⟩)
        (hc : c (Fin.last i.val) = 𝟙 (B i.castSucc))
        (hb : ∀ j : Fin i.val, c j.succ ≫ b ⟨j.val, by omega⟩ = c j.castSucc)
        (g : Fin (2 * r) → Γ((B i.castSucc).left, U)),
        (∀ j, ((s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ j))))).comap
          (c 0 ≫ e₀.hom).left).ideal U = Ideal.span {g j}) →
        let ρ := ((η i.castSucc).appLE U.1 ⊤ hηU ≫
          (Scheme.ΓSpecIso W₀.left.functionField).hom).hom
        ∃ (t₀ : W₀.left.functionField) (ε₀ : Γ((B i.castSucc).left, U)ˣ),
          t₀ ≠ 0 ∧ Subfield.closure (Set.range ρ ∪ {t₀}) = ⊤ ∧
          t₀ ^ S.m = ρ (ε₀ : Γ((B i.castSucc).left, U)) *
            ∏ j, ρ (g j) ^ (supplier_chart_exponents S).get (σ j) := by
  let X := (B i.castSucc).left
  let x₀ : X := x.left (IsLocalRing.closedPoint ℂ)
  let ρx := s2v_l1b_kval_stalkMap (K := W₀.left.functionField) X x₀ κ
  have hrange : Set.range ρ = Set.range ρx := by
    rw [hρ]
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨eR v, rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨eR.symm v, ?_⟩
      change ρx (eR (eR.symm v)) = ρx v
      rw [eR.apply_symm_apply]
  let εx : (X.presheaf.stalk x₀)ˣ := Units.map eR.toRingHom ε
  have hgenx : Subfield.closure (Set.range ρx ∪ {t}) = ⊤ := by
    rwa [hrange] at hgen
  have htx : t ^ S.m = ρx (εx : X.presheaf.stalk x₀) *
      ∏ j, ρx (X.presheaf.germ V.1 x₀ hxV (gV j)) ^ (supplier_chart_exponents S).get (σ j) := by
    change t ^ S.m =
      (s2v_l1b_kval_stalkMap (K := W₀.left.functionField) (B i.castSucc).left
        (x.left (IsLocalRing.closedPoint ℂ)) κ) (eR (ε : R)) *
      ∏ j, (s2v_l1b_kval_stalkMap (K := W₀.left.functionField) (B i.castSucc).left
        (x.left (IsLocalRing.closedPoint ℂ)) κ)
          (((B i.castSucc).left.presheaf.germ V.1
            (x.left (IsLocalRing.closedPoint ℂ)) hxV).hom (gV j)) ^
          (supplier_chart_exponents S).get (σ j)
    simpa only [hρ, RingHom.comp_apply, hf, hn, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, eR.apply_symm_apply] using ht
  obtain ⟨U₀, hxU₀, hlocal⟩ := s2v_l1b_stalk_weighted_equation_spread (K := W₀.left.functionField)
    X x₀ (η i.castSucc) κ hκ V hxV
    (fun j => (s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ j))))).comap
      (cV 0 ≫ e₀.hom).left) gV hgV
    (fun j => (supplier_chart_exponents S).get (σ j)) t S.m εx hgenx htx
  refine ⟨U₀, hxU₀, ?_⟩
  intro U hU hxU hηU c hc hb g hg
  have hcc : ∀ j, c j = cV j := by
    apply Fin.reverseInduction
    · exact hc.trans hcV.symm
    · intro j ih
      rw [← hb j, ← hbV j, ih]
  have hg' : ∀ j, ((s2c_branchIdeal Z B₀ h γ
      (Point.map p₀ (eY (y (σ j))))).comap (cV 0 ≫ e₀.hom).left).ideal U =
      Ideal.span {g j} := by
    simpa only [hcc 0] using hg
  obtain ⟨ε₀, hgen₀, ht₀⟩ := hlocal U hU hxU hηU g hg'
  exact ⟨t, ε₀, hne, hgen₀, ht₀⟩


end HodgeLean.Foundations.Program.SupplierTower
