module

public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierCyclicPowerAction
public import HodgeLean.Foundations.Program.SchoenProjectiveActionQuotient
public import HodgeLean.Foundations.Program.SchoenTowerA2
public import HodgeLean.Foundations.Program.G32Native.SelectedCoverDescent
public import HodgeLean.Foundations.GeometricIntegralityC

/-!
# the tower prefix over every supplier chart (proofs)

Proofs for `SupplierChartPrefixOfModels` (`SupplierChartPrefixOfModels.lean`), typed over
`{G} [Group G] [Finite G] (S : SupplierChartData G)`: the power quotients, the cover descent, the
residual deck, and the prefix itself. Bodies are retyped from G32's
`g32n_selected_power_quotients`, `g32w_selectedCoverDescent`, `g32w_selectedResidualDeck` and
`g32SchoenRoute_prefixOfModels`, which use G32's group only through the type of `S`.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators

namespace HodgeLean.Foundations.Program.SupplierChartPrefixOfModelsProofs

open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.SupplierSchoenRoute

/-- The chart coordinate action satisfies the identity and composition laws of the generic cyclic
coordinate action (`supplier_coordinateAction_laws`), of which it is a restatement.
Source: Schoen, Compositio Math. 65 (1988), §2, coordinate action on the product;
`supplier_coordinateAction_laws`. -/
theorem chart_action_laws {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ) :
    supplierChart_s2_action S Y a e h 0 1 = 𝟙 (g3_power Y h) ∧
    ∀ (v w : Fin h → ZMod S.m) (σ τ : Equiv.Perm (Fin h)),
      supplierChart_s2_action S Y a e h v σ ≫ supplierChart_s2_action S Y a e h w τ =
        supplierChart_s2_action S Y a e h (fun i => w i + v (τ.symm i)) (τ * σ) :=
  supplier_coordinateAction_laws Y a e ha1 hamul h

/-- The zero-sum chart action has a projective quotient with descent to every target.
Source: `s2_finiteAction_projectiveQuotient`; G32 v1.0.1
`g32n_selected_projective_power_quotient`. -/
theorem chart_projective_power_quotient {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ) :
    ∃ (W : Over (Spec ↧ℂ)) (q : g3_power Y h ⟶ W),
      IsIntegral W.left ∧ IsProjective W.hom ∧ IsFinite q.left ∧
      Function.Surjective (Point.map q) ∧
      (∀ (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e h v σ ≫ q = q) ∧
      (∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y h ⟶ T),
        (∀ (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)),
          ∑ i, v i = 0 → supplierChart_s2_action S Y a e h v σ ≫ f = f) →
        ∃! d : W ⟶ T, q ≫ d = f) := by
  letI := spec_g3b_geometricallyIntegral Y
  let A := supplier_sumZeroActionGroup Y a e ha1 hamul h
  let : Finite A := supplier_sumZeroActionGroup_finite Y a e ha1 hamul h
  let ρ : A →* Aut (g3_power Y h) := A.subtype
  let gOf (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h))
      (hv : ∑ i, v i = 0) : A :=
    ⟨Aut.of (supplier_coordinateActionIso Y a e ha1 hamul h v σ), v, σ, hv, rfl⟩
  obtain ⟨W, q, hW, hproper, hfinite, hsurj, hinv, _, hdesc, _⟩ :=
    s2_finiteAction_projectiveQuotient (g3_power Y h) A ρ
  refine ⟨W, q, hW, hproper, hfinite, hsurj, ?_, ?_⟩
  · intro v σ hv
    exact hinv (gOf v σ hv)
  · intro T f hf
    apply hdesc T f
    intro g
    obtain ⟨v, σ, hv, hrep⟩ := g.property
    change g.val.asIso.hom ≫ f = f
    rw [hrep]
    exact hf v σ hv

/-- The chart coordinate action becomes the same permutation after the curve quotient.
Source: Schoen, Compositio Math. 65 (1988), §2, p. 12; G32 v1.0.1 `g32w_action_powerMap`. -/
theorem chart_action_powerMap {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    {Y Z : Over (Spec ↧ℂ)}
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (p : Y ⟶ Z) (hp : ∀ u, a u ≫ p = p)
    (n : ℕ) (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)) :
    supplierChart_s2_action S Y a e n v τ ≫ s2_powerMap p n =
      s2_powerMap p n ≫ s2_permute Z n τ := by
  apply s2_product_hom_ext n
  intro i
  simp only [Category.assoc, s2_powerMap, s2_permute, supplierChart_s2_action,
    s2_check_lift_proj]
  rw [← Category.assoc, s2_check_lift_proj, Category.assoc, hp]

/-- The universal property of an invariant quotient detects equality after the projection.
Source: G32 v1.0.1 `g32w_quotient_hom_ext`. -/
theorem chart_quotient_hom_ext {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (n : ℕ) {W : Over (Spec ↧ℂ)} (q : g3_power Y n ⟶ W)
    (hqinv : ∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v τ ≫ q = q)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v τ ≫ f = f) →
      ∃! u : W ⟶ T, q ≫ u = f)
    {T : Over (Spec ↧ℂ)} (f g : W ⟶ T) (hfg : q ≫ f = q ≫ g) : f = g := by
  have hi : ∀ v τ, ∑ i, v i = 0 →
      supplierChart_s2_action S Y a e n v τ ≫ (q ≫ f) = q ≫ f := by
    intro v τ hv
    rw [← Category.assoc, hqinv v τ hv]
  obtain ⟨u, _, hu⟩ := hq T (q ≫ f) hi
  exact (hu f rfl).trans (hu g hfg.symm).symm

/-- Every coordinate translation descends through the zero-sum quotient.
Source: Schoen, Compositio Math. 65 (1988), §1, p. 5; G32 v1.0.1 `g32w_translation_descends`. -/
theorem chart_translation_descends {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) {W : Over (Spec ↧ℂ)} (q : g3_power Y n ⟶ W)
    (hqinv : ∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v τ ≫ q = q)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v τ ≫ f = f) →
      ∃! u : W ⟶ T, q ≫ u = f)
    (w : Fin n → ZMod S.m) :
    ∃! d : W ⟶ W, q ≫ d = supplierChart_s2_action S Y a e n w 1 ≫ q := by
  apply hq
  intro v τ hv
  let z : Fin n → ZMod S.m := fun i => w i + v i - w (τ.symm i)
  have hz : ∑ i, z i = 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp, hv,
      add_zero, sub_self]
  have hc : supplierChart_s2_action S Y a e n v τ ≫ supplierChart_s2_action S Y a e n w 1 =
      supplierChart_s2_action S Y a e n w 1 ≫ supplierChart_s2_action S Y a e n z τ := by
    rw [(chart_action_laws S Y a e ha1 hamul n).2, (chart_action_laws S Y a e ha1 hamul n).2]
    simp only [one_mul, mul_one, Equiv.Perm.one_symm, Equiv.Perm.one_apply]
    congr 1
    funext i
    dsimp [z]
    abel
  rw [← Category.assoc, hc, Category.assoc, hqinv z τ hz]

/-- Powers of a descended translation keep the coordinate square.
Source: G32 v1.0.1 `g32w_translation_power`. -/
theorem chart_translation_power {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) {W : Over (Spec ↧ℂ)} (q : g3_power Y n ⟶ W)
    (w : Fin n → ZMod S.m) (d : W ⟶ W)
    (hd : q ≫ d = supplierChart_s2_action S Y a e n w 1 ≫ q) (k : ℕ) :
    q ≫ (End.of d ^ k).asHom = supplierChart_s2_action S Y a e n (k • w) 1 ≫ q := by
  induction k with
  | zero =>
    simpa only [pow_zero, End.one_asHom, zero_nsmul, Category.comp_id,
      (chart_action_laws S Y a e ha1 hamul n).1, Category.id_comp]
  | succ k ih =>
    rw [pow_succ']
    change q ≫ ((End.of d ^ k).asHom ≫ d) = _
    rw [← Category.assoc, ih, Category.assoc, hd, ← Category.assoc,
      (chart_action_laws S Y a e ha1 hamul n).2]
    congr 2
    simp only [one_mul, Equiv.Perm.one_symm, Equiv.Perm.one_apply, succ_nsmul,
      Pi.add_apply, Pi.smul_apply]
    funext i
    exact add_comm _ _

/-- A descended coordinate translation has order dividing `m`.
Source: G32 v1.0.1 `g32w_translation_order`. -/
theorem chart_translation_order {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) {W : Over (Spec ↧ℂ)} (q : g3_power Y n ⟶ W)
    (hqinv : ∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v τ ≫ q = q)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v τ ≫ f = f) →
      ∃! u : W ⟶ T, q ≫ u = f)
    (w : Fin n → ZMod S.m) (d : W ⟶ W)
    (hd : q ≫ d = supplierChart_s2_action S Y a e n w 1 ≫ q) :
    (End.of d ^ S.m).asHom = 𝟙 W := by
  apply chart_quotient_hom_ext S Y a e n q hqinv hq
  rw [chart_translation_power S Y a e ha1 hamul n q w d hd]
  have hz : S.m • w = 0 := by
    funext i
    change S.m • w i = 0
    rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod S.m) S.m, zero_mul]
  rw [hz, (chart_action_laws S Y a e ha1 hamul n).1, Category.id_comp, Category.comp_id]

/-- Proofs for `supplierChart_power_quotients`. Source: Schoen, Compositio Math. 65 (1988), §1 and
§2 (p. 12); G32 v1.0.1 `g32n_selected_power_quotients`. -/
theorem supplierChart_power_quotients_aux {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y Z : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (hdimZ : TopologicalSpace.dim Z.left = 1)
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (h : ℕ) :
    ∃ (W₀ B₀ : Over (Spec ↧ℂ)),
    ∃ inst7 : IsIntegral W₀.left,
      let := inst7
    ∃ inst8 : IsProjective W₀.hom,
      let := inst8
    ∃ inst9 : IsIntegral B₀.left,
      let := inst9
    ∃ inst10 : Smooth B₀.hom,
      let := inst10
    ∃ inst11 : IsProjective B₀.hom,
      let := inst11
    ∃ (q₀ : g3_power Y (h + 1) ⟶ W₀),
    ∃ inst17 : IsFinite q₀.left,
      let := inst17
    ∃ (_ : Function.Surjective (Point.map q₀)),
    ∃ (_ : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
        ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ q₀ = q₀),
    ∃ (_ : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ T),
        (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
          ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ f = f) →
        ∃! u : W₀ ⟶ T, q₀ ≫ u = f),
    ∃ (γ : g3_power Z (h + 1) ⟶ B₀),
    ∃ inst18 : IsFinite γ.left,
      let := inst18
    ∃ (_ : Function.Surjective (Point.map γ)),
    ∃ (_ : ∀ τ, s2_permute Z (h + 1) τ ≫ γ = γ),
    (∀ (T : Over (Spec ↧ℂ)) (f : g3_power Z (h + 1) ⟶ T),
        (∀ τ, s2_permute Z (h + 1) τ ≫ f = f) →
        ∃! u : B₀ ⟶ T, γ ≫ u = f) := by
  obtain ⟨W, q, hWi, hWp, hqf, hqs, hqi, hqd⟩ :=
    chart_projective_power_quotient S Y a e ha1 hamul (h + 1)
  obtain ⟨B, γ, hBi, hBs, hBp, _, hγf, hγs, hγi, _, hγd⟩ :=
    s2_symmetric_power Z hdimZ (h + 1)
  exact ⟨W, B, hWi, hWp, hBi, hBs, hBp, q, hqf, hqs, hqi, hqd,
    γ, hγf, hγs, hγi, hγd⟩

/-- Proofs for `supplierChart_coverDescent`. Source: Schoen, Compositio Math. 65 (1988), §2 (p. 12,
the map `β₀`); G32 v1.0.1 `g32w_selectedCoverDescent`. -/
theorem supplierChart_coverDescent_aux {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y Z W₀ B₀ : Over (Spec ↧ℂ))
    [IsProjective W₀.hom] [IsProjective B₀.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (p₀ : Y ⟶ Z) [IsFinite p₀.left]
    (hp₀ : ∀ u, a u ≫ p₀ = p₀) (h : ℕ)
    (q₀ : g3_power Y (h + 1) ⟶ W₀) [IsFinite q₀.left]
    (hqsurj : Function.Surjective (Point.map q₀))
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ T),
      (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
        ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ f = f) →
      ∃! u : W₀ ⟶ T, q₀ ≫ u = f)
    (γ : g3_power Z (h + 1) ⟶ B₀) [IsFinite γ.left]
    (hγinv : ∀ τ, s2_permute Z (h + 1) τ ≫ γ = γ) :
    ∃ (β₀ : W₀ ⟶ B₀), ∃ inst19 : IsFinite β₀.left,
      let := inst19
      q₀ ≫ β₀ = s2_powerMap p₀ (h + 1) ≫ γ := by
  obtain ⟨β₀, hβ₀, _⟩ := hq B₀ (s2_powerMap p₀ (h + 1) ≫ γ) (by
    intro v τ hv
    rw [← Category.assoc, chart_action_powerMap S a e p₀ hp₀,
      Category.assoc, hγinv])
  letI : IsFinite (s2_powerMap p₀ (h + 1)).left := g32w_power_finite Y Z p₀ (h + 1)
  letI : IsFinite (q₀ ≫ β₀).left := by
    rw [hβ₀]
    exact inferInstanceAs (IsFinite ((s2_powerMap p₀ (h + 1)).left ≫ γ.left))
  exact ⟨β₀, g32w_finite_descended_map q₀ hqsurj β₀, hβ₀⟩

/-- Proofs for `supplierChart_residualDeck`. Source: Schoen, Compositio Math. 65 (1988), §1 (p. 5,
the map `δ`); G32 v1.0.1 `g32w_selectedResidualDeck`. -/
theorem supplierChart_residualDeck_aux {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) {W : Over (Spec ↧ℂ)} (q : g3_power Y n ⟶ W)
    (hqinv : ∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v τ ≫ q = q)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v τ ≫ f = f) →
      ∃! u : W ⟶ T, q ≫ u = f)
    {Z B : Over (Spec ↧ℂ)} (p₀ : Y ⟶ Z)
    (hp₀ : ∀ u, a u ≫ p₀ = p₀)
    (γ : g3_power Z n ⟶ B) (β₀ : W ⟶ B)
    (hβ₀ : q ≫ β₀ = s2_powerMap p₀ n ≫ γ) (hh : 0 < n) :
    ∃ d₀ : W ⟶ W, d₀ ≫ β₀ = β₀ ∧
      q ≫ d₀ = supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hh 1) 1 ≫ q ∧
      (End.of d₀ ^ S.m).asHom = 𝟙 W := by
  obtain ⟨d, hd, _⟩ := chart_translation_descends S Y a e ha1 hamul n q hqinv hq
    (supplierChart_s2_delta S n hh 1)
  refine ⟨d, ?_, hd, chart_translation_order S Y a e ha1 hamul n q hqinv hq _ d hd⟩
  apply chart_quotient_hom_ext S Y a e n q hqinv hq
  rw [← Category.assoc, hd, Category.assoc, hβ₀, ← Category.assoc]
  suffices hs : supplierChart_s2_action S Y a e n (supplierChart_s2_delta S n hh 1) 1 ≫
      s2_powerMap p₀ n = s2_powerMap p₀ n by rw [hs]
  apply s2_product_hom_ext n
  intro i
  simp only [s2_powerMap, Category.assoc, s2_check_lift_proj]
  rw [← Category.assoc]
  simp only [supplierChart_s2_action, s2_check_lift_proj, Equiv.Perm.one_symm,
    Equiv.Perm.one_apply, Category.assoc, hp₀]

/-- Proofs for `supplierChartPrefixOfModels_holds`. Source: Schoen, Compositio Math. 65 (1988), §1
and Lemmas 2.4-2.5; G32 v1.0.1 `g32SchoenRoute_prefixOfModels`. -/
theorem supplierChartPrefixOfModels_holds_aux : SupplierChartPrefixOfModels := by
  intro G _ _ n cover S M h
  let := M.integralY
  let := M.smoothY
  let := M.projectiveY
  let := M.integralZ
  let := M.smoothZ
  let := M.projectiveZ
  let := M.finiteP
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  obtain ⟨W₀, B₀, hWi, hWp, hBi, hBs, hBp, q₀, hqf, hqsurj, hqinv, hq,
    gamma, hγf, hγsurj, hγinv, hγ⟩ :=
      supplierChart_power_quotients_aux S M.Y M.Z M.dimZ M.a e M.a_one M.a_mul h
  let := hWi
  let := hWp
  let := hBi
  let := hBs
  let := hBp
  let := hqf
  let := hγf
  obtain ⟨β₀, hβf, hβ₀⟩ := supplierChart_coverDescent_aux S M.Y M.Z W₀ B₀ M.a e M.p₀
    M.a_over h q₀ hqsurj hq gamma hγinv
  let := hβf
  obtain ⟨d₀, hd₀, hgenerator, horder₀⟩ :=
    supplierChart_residualDeck_aux S M.Y M.a e M.a_one M.a_mul (h + 1) q₀ hqinv hq M.p₀
      M.a_over gamma β₀ hβ₀ (Nat.succ_pos h)
  have horder : End.of d₀ ^ S.m = 1 := End.ext horder₀
  have : IsIso d₀ :=
    (isUnit_iff_isIso _).mp (IsUnit.of_pow_eq_one horder (NeZero.ne S.m))
  exact ⟨{
    W₀ := W₀, B₀ := B₀, q₀ := q₀, «γ» := gamma, β₀ := β₀, d₀ := asIso d₀
    q_surjective := hqsurj, gamma_surjective := hγsurj
    q_invariant := hqinv, q_universal := hq
    gamma_invariant := hγinv, gamma_universal := hγ
    beta_square := hβ₀, deck_over := hd₀, generator := hgenerator }⟩

end HodgeLean.Foundations.Program.SupplierChartPrefixOfModelsProofs
