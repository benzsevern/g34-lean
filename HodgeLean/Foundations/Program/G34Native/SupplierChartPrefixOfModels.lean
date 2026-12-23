module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartPrefixOfModelsProofs

/-!
# the tower prefix over every supplier chart

Statements of unit U1, over `{G} [Group G] [Finite G] (S : SupplierChartData G)`:

* `supplierChart_power_quotients`: the zero-sum power quotient `W₀` of `Y^{h+1}` and the
  symmetric power `B₀` of `Z^{h+1}`, with their universal properties;
* `supplierChart_coverDescent`: the descent `β₀ : W₀ → B₀` of the power map of `p₀`;
* `supplierChart_residualDeck`: the descent `d₀` of the first-coordinate residual translation, a
  deck of `W₀ → B₀` of order dividing `m`;
* `supplierChartPrefixOfModels_holds : SupplierChartPrefixOfModels`: the prefix of every height
  over every system of curve models (unit L2 of the Schoen adaptation route), assembled from the
  three statements above.

Scope: these are the G32 tower steps `g32n_selected_power_quotients`,
`g32w_selectedCoverDescent`, `g32w_selectedResidualDeck` and `g32SchoenRoute_prefixOfModels` with
`S : g32p_Supplier` replaced by a chart over any finite group; G32's statement is their instance at
`S.toChart` (`supplierChartPrefixOfModels_g32` in the Checks module). Nothing here constructs curve
models; the normalization tower (L3) is unit U2.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators

namespace HodgeLean.Foundations.Program

open HodgeLean.Foundations.Program.SupplierSchoenRoute

/-- **U1, power quotients.** Over a supplier chart, the zero-sum coordinate action on `Y^{h+1}` has
a projective quotient `W₀` with descent to every target, and `Z^{h+1}` has the symmetric power
`B₀` with descent to every symmetric target. The chart form of G32's
`g32n_selected_power_quotients`, over every finite group.
Source: Schoen, Compositio Math. 65 (1988), §1 and §2 (p. 12); G32 v1.0.1
`g32n_selected_power_quotients`. -/
theorem supplierChart_power_quotients {G : Type} [Group G] [Finite G]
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
        ∃! u : B₀ ⟶ T, γ ≫ u = f) :=
  SupplierChartPrefixOfModelsProofs.supplierChart_power_quotients_aux S Y Z hdimZ a e ha1 hamul h

/-- **U1, cover descent.** The power map of `p₀ : Y → Z` descends to a finite map `β₀ : W₀ → B₀`
with `q₀ ≫ β₀ = p₀^{h+1} ≫ γ`. The chart form of G32's `g32w_selectedCoverDescent`.
Source: Schoen, Compositio Math. 65 (1988), §2 (p. 12, the map `β₀`); G32 v1.0.1
`g32w_selectedCoverDescent`. -/
theorem supplierChart_coverDescent {G : Type} [Group G] [Finite G]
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
      q₀ ≫ β₀ = s2_powerMap p₀ (h + 1) ≫ γ :=
  SupplierChartPrefixOfModelsProofs.supplierChart_coverDescent_aux S Y Z W₀ B₀ a e p₀ hp₀ h q₀ hqsurj hq
    γ hγinv

/-- **U1, residual deck.** The first-coordinate translation by the residual generator descends to a
deck `d₀` of `W → B` of order dividing `m`. The chart form of G32's `g32w_selectedResidualDeck`.
Source: Schoen, Compositio Math. 65 (1988), §1 (p. 5, the map `δ`); G32 v1.0.1
`g32w_selectedResidualDeck`. -/
theorem supplierChart_residualDeck {G : Type} [Group G] [Finite G]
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
      (End.of d₀ ^ S.m).asHom = 𝟙 W :=
  SupplierChartPrefixOfModelsProofs.supplierChart_residualDeck_aux S Y a e ha1 hamul n q hqinv hq p₀ hp₀
    γ β₀ hβ₀ hh

/-- **U1 (L2, general).** Every system of curve models over every supplier chart has a tower prefix
of every height: power quotient, symmetric power, descent and residual deck.
Source: Schoen, Compositio Math. 65 (1988), §1 and Lemmas 2.4-2.5; G34 v1.5
(weil-qsqrt3-v1.5.tex), Lemma 4.4 (lines 249-256); G32 v1.0.1 `g32SchoenRoute_prefixOfModels`. -/
theorem supplierChartPrefixOfModels_holds : SupplierChartPrefixOfModels :=
  SupplierChartPrefixOfModelsProofs.supplierChartPrefixOfModels_holds_aux

/-- The chart coordinate action in U1's statements is the generic cyclic coordinate action of
`SupplierCyclicPowerAction`.
Source: Schoen, Compositio Math. 65 (1988), §1, p. 5. -/
example {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y)) (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (h : ℕ) (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)) :
    supplierChart_s2_action S Y a e h v σ = supplier_coordinateAction Y a e h v σ := rfl

/-- U1 at height `0`: a prefix over `Y¹`. -/
example {G : Type} [Group G] [Finite G] {n : ℕ} {cover : G34Native.GaloisCurveCover G n}
    {S : SupplierChartData G} (M : SupplierChartCurveModels cover S) :
    Nonempty (SupplierChartPrefix M 0) :=
  supplierChartPrefixOfModels_holds M 0

end HodgeLean.Foundations.Program
