module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierCyclicPowerAction
public import HodgeLean.Foundations.Program.SchoenRetainedQuotientNormality
public import HodgeLean.Foundations.Program.G32Native.SelectedResidualDeckNative
public import HodgeLean.Foundations.Program.G32Native.SelectedCurveQuotientRows
public import HodgeLean.Foundations.Program.G32Native.SelectedInitialNormalization

/-!
# Quotient steps of the Schoen tower over a supplier chart

Group-generic copies, over `{G} [Group G] [Finite G] (S : SupplierChartData G)`, of the G32-typed
quotient steps that the paired normalization tower reads and that
no sibling unit already carries: the finite normal zero-sum quotient, the normality of a retained
quotient and the initial normalization. The coordinate action laws, curve-quotient rows,
quotient extensionality and translation order are unit U3's `SupplierTower.s2_coordinateAction_laws`
and `SupplierTower.selectedCurveQuotientRows` and unit U1's
`SupplierChartPrefixOfModelsProofs.chart_*`. Each body is the G32 body with `g32p_Supplier`
replaced by `SupplierChartData G` and `s2_action`/`s2_delta` by
`supplierChart_s2_action`/`supplierChart_s2_delta`; no body uses the group beyond these types.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators

namespace HodgeLean.Foundations.Program.SupplierTowerQuotientSteps

open HodgeLean.Foundations.Program

/-- The prescribed zero-sum and permutation action has an actual finite proper quotient, including
its retained complex-point fibres and categorical property.
Source: Schoen, Compositio Math. 65 (1988), §§1-2;
retyped from `s2_sumZero_normalProperQuotient` over `SupplierChartData`. -/
theorem sumZero_normalProperQuotient {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ) :
    ∃ (W : Over (Spec ↧ℂ)) (q : g3_power Y h ⟶ W),
      IsIntegral W.left ∧ IsProper W.hom ∧ zmtiso_IsNormal W.left ∧ IsFinite q.left ∧
      Function.Surjective (Point.map q) ∧
      (∀ (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e h v σ ≫ q = q) ∧
      (∀ x y : ComplexPoint (g3_power Y h), Point.map q x = Point.map q y ↔
        ∃ (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)),
          ∑ i, v i = 0 ∧ Point.map (supplierChart_s2_action S Y a e h v σ) x = y) ∧
      (∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y h ⟶ T),
        (∀ (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)),
          ∑ i, v i = 0 → supplierChart_s2_action S Y a e h v σ ≫ f = f) →
        ∃! d : W ⟶ T, q ≫ d = f) := by
  letI := spec_g3b_geometricallyIntegral Y
  let K := supplier_sumZeroActionGroup Y a e ha1 hamul h
  letI : Finite K := supplier_sumZeroActionGroup_finite Y a e ha1 hamul h
  let ρ : K →* Aut (g3_power Y h) := K.subtype
  let gOf (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h))
      (hv : ∑ i, v i = 0) : K :=
    ⟨Aut.of (supplier_coordinateActionIso Y a e ha1 hamul h v σ), v, σ, hv, rfl⟩
  obtain ⟨W, q, hW, hproper, hfinite, hsurj, hinv, horbit, hdesc, hnormal⟩ :=
    s2_finiteAction_properQuotient (g3_power Y h) K ρ
  refine ⟨W, q, hW, hproper, (hnormal inferInstance), hfinite, hsurj, ?_, ?_, ?_⟩
  · intro v σ hv
    exact hinv (gOf v σ hv)
  · intro x y
    constructor
    · intro hxy
      obtain ⟨g, hg⟩ := (horbit x y).mp hxy
      obtain ⟨v, σ, hv, hrep⟩ := g.property
      refine ⟨v, σ, hv, ?_⟩
      change Point.map g.val.asIso.hom x = y at hg
      rw [hrep] at hg
      exact hg
    · rintro ⟨v, σ, hv, hxy⟩
      exact (horbit x y).mpr ⟨gOf v σ hv, hxy⟩
  · intro T f hf
    apply hdesc T f
    intro g
    obtain ⟨v, σ, hv, hrep⟩ := g.property
    change g.val.asIso.hom ≫ f = f
    rw [hrep]
    exact hf v σ hv

/-- Every retained categorical zero-sum quotient has integrally closed actual local rings.
Source: Schoen, Compositio Math. 65 (1988), §§1-2;
retyped from `s2_retainedQuotient_normal` over `SupplierChartData`. -/
theorem retainedQuotient_normal {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ)
    (W : Over (Spec ↧ℂ)) (q : g3_power Y h ⟶ W)
    (hqinv : ∀ (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e h v σ ≫ q = q)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y h ⟶ T),
      (∀ (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e h v σ ≫ f = f) →
      ∃! d : W ⟶ T, q ≫ d = f) :
    ∀ x : W.left, IsIntegrallyClosed (W.left.presheaf.stalk x) := by
  obtain ⟨W', q', _, _, hnormal, _, _, hqinv', _, hq'⟩ :=
    sumZero_normalProperQuotient S Y a e ha1 hamul h
  obtain ⟨f, hf, _⟩ := hq W' q' hqinv'
  obtain ⟨g, hg, _⟩ := hq' W q hqinv
  have hfg : f ≫ g = 𝟙 W := by
    obtain ⟨u, _, hu⟩ := hq W q hqinv
    apply (hu (f ≫ g) ?_).trans (hu (𝟙 W) ?_).symm
    · rw [← Category.assoc, hf, hg]
    · exact Category.comp_id q
  have hgf : g ≫ f = 𝟙 W' := by
    obtain ⟨u, _, hu⟩ := hq' W' q' hqinv'
    apply (hu (g ≫ f) ?_).trans (hu (𝟙 W') ?_).symm
    · rw [← Category.assoc, hg, hf]
    · exact Category.comp_id q'
  let eW : W' ≅ W := ⟨g, f, hgf, hfg⟩
  let eS : W'.left ≅ W.left := (Over.forget (Spec ↧ℂ)).mapIso eW
  intro x
  let r := (asIso (eS.inv.stalkMap x)).commRingCatIsoToRingEquiv
  obtain ⟨hdom, hnormal'⟩ := hnormal (eS.inv x)
  letI := hdom
  letI := hnormal'
  exact IsIntegrallyClosed.of_equiv r

/-- The native initial identification uses the original quotient and generic source.
Source: Schoen, Compositio Math. 65 (1988), §§1-2;
retyped from `g32w_selected_initial_normalization` over `SupplierChartData`. -/
theorem initial_normalization
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W₀ B₀ : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] [IsIntegral W₀.left]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (h : ℕ) (q₀ : g3_power Y (h + 1) ⟶ W₀)
    (hqinv : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
      ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ q₀ = q₀)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ T),
      (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
        ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ f = f) →
      ∃! u : W₀ ⟶ T, q₀ ≫ u = f)
    (β₀ : W₀ ⟶ B₀) [IsFinite β₀.left]
    (r : ℕ) (B : Fin (r + 1) → Over (Spec ↧ℂ)) (e₀ : B 0 ≅ B₀)
    (η : ∀ i, Spec W₀.left.functionField ⟶ (B i).left)
    [∀ i, QuasiCompact (η i)] [∀ i, QuasiSeparated (η i)]
    (hη₀ : η 0 ≫ e₀.hom.left =
      W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ β₀.left) :
    ∃ eW : s2b_normalizationOver (B 0) (η 0) ≅ W₀,
      eW.hom ≫ β₀ = s2b_normalizationMap (B 0) (η 0) ≫ e₀.hom ∧
      (η 0).toNormalization ≫ eW.hom.left =
        W₀.left.fromSpecStalk (genericPoint W₀.left) := by
  exact g32w_initial_normalization W₀ B₀ (B 0)
    (retainedQuotient_normal S Y a e ha1 hamul (h + 1) W₀ q₀ hqinv hq)
    β₀ e₀ (η 0) hη₀

end HodgeLean.Foundations.Program.SupplierTowerQuotientSteps
