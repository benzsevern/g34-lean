module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCoordinateActionLaws
public import HodgeLean.Foundations.Program.SupplierTower.WitnessSelectionInitialCover
public import HodgeLean.Foundations.Program.G32Native.SelectedTowerGenericAvoidance

/-! # Supplier-chart retype of the initial paired étale open and the residual deck lemmas
Group-generic copies, over `S : SupplierChartData G`, of `G32Native.selected_initial_paired_etale_open`
(`G32Native/SelectedInitialPairedEtale.lean`), `g32w_quotient_hom_ext`
(`G32Native/SelectedResidualDeck.lean`) and `g32w_translation_power`
(`G32Native/SelectedResidualDeckNative.lean`). The proofs are the originals with the supplier
retyped; the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- The retained quotient is étale on the paired branch complement containing
the generic image of the selected slice.
Generic retype of `HodgeLean.Foundations.Program.G32Native.selected_initial_paired_etale_open` over a
supplier chart `S : SupplierChartData G` of any finite group (L4b retype unit B1).
Source: Schoen (1988), p. 15; SGA 1, Exposé I, §§9–10. -/
theorem selected_initial_paired_etale_open
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z W B : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsIntegral W.left] [IsProjective W.hom]
    [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a)
    (p : Y ⟶ Z) (hp : ∀ u, a u ≫ p = p)
    (hpsurj : Function.Surjective (Point.map p))
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p x = Point.map p y ↔
      ∃ u, Point.map (a u) x = y)
    (T I : Type*) [Finite I] [MulAction (S.H ⧸ S.χ.ker) T]
    (eY : T ≃ ComplexPoint Y)
    (hpointAction : ∀ u z, Point.map (a u) (eY z) = eY (u • z))
    (marks : I → ComplexPoint Z)
    (hbranch : ∀ z : T, MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
      ∃ i, Point.map p (eY z) = marks i)
    (h : ℕ) (hh : 0 < h + 1)
    (q : g3_power Y (h + 1) ⟶ W) [IsFinite q.left]
    (hqsurj : Function.Surjective (Point.map q))
    (hqinv : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
      ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ q = q)
    (hq : ∀ (A : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ A),
      (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
        ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ f = f) →
      ∃! u : W ⟶ A, q ≫ u = f)
    (γ : g3_power Z (h + 1) ⟶ B) [IsFinite γ.left]
    (hγsurj : Function.Surjective (Point.map γ))
    (hγinv : ∀ τ, s2_permute Z (h + 1) τ ≫ γ = γ)
    (hγ : ∀ (A : Over (Spec ↧ℂ)) (f : g3_power Z (h + 1) ⟶ A),
      (∀ τ, s2_permute Z (h + 1) τ ≫ f = f) → ∃! u : B ⟶ A, γ ≫ u = f)
    (β : W ⟶ B) [IsFinite β.left] (hβ : q ≫ β = s2_powerMap p (h + 1) ≫ γ)
    (d : W ⟶ W) (hd : d ≫ β = β) (horder : End.of d ^ S.m = 1)
    (hgenerator : q ≫ d =
      supplierChart_s2_action S Y a e (h + 1) (supplierChart_s2_delta S (h + 1) hh 1) 1 ≫ q)
    (Q : Over (Spec ↧ℂ)) [IsIntegral Q.left]
    (k r : ℕ) (hk : 0 < k)
    (eQ : Q ≅ Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)))
    (ℓ₀ : Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)) ⟶ B)
    (σ : Fin (2 * r) ≃ I)
    (hpair : ∀ i : Fin r,
      (s2c_branchIdeal Z B h γ (marks (σ ⟨2 * i.val, by omega⟩))).comap
        (eQ.hom ≫ ℓ₀).left =
      (s2c_branchIdeal Z B h γ (marks (σ ⟨2 * i.val + 1, by omega⟩))).comap
        (eQ.hom ≫ ℓ₀).left)
    (hsingle : ∀ i : Fin r, Nonempty (s2c_subscheme Q
      ((s2c_branchIdeal Z B h γ (marks (σ ⟨2 * i.val, by omega⟩))).comap
        (eQ.hom ≫ ℓ₀).left) ≅
      Over.mk (ProjectiveSpace.toBase (Fin (k - 1 + 1)) (Spec ↧ℂ)))) :
    ∃ U : B.left.Opens,
      (eQ.hom ≫ ℓ₀).left (genericPoint Q.left) ∈ U ∧
      Etale (β.left ∣_ U) ∧
      Smooth ((β.left ⁻¹ᵁ U).ι ≫ W.hom) := by
  obtain ⟨U, hU, hgen⟩ := G32Native.selected_paired_slice_generic_open Q k r hk eQ B ℓ₀
    (fun t => s2c_branchIdeal Z B h γ (marks (σ t))) hpair hsingle
  have hav : ∀ i, ∀ b ∈ U, b ∉ (s2c_branchIdeal Z B h γ (marks i)).support := by
    intro i b hb
    simpa only [σ.apply_symm_apply] using (hU b).mp hb (σ.symm i)
  obtain ⟨het, hsm⟩ := SupplierTower.initial_cover_smooth_open
    S Y Z W B a e ha1 hamul hinj p hp hpsurj hporbit T I eY hpointAction
    marks hbranch h hh q hqsurj hqinv hq γ hγsurj hγinv hγ β hβ
    d hd horder hgenerator U hav
  exact ⟨U, hgen, het, hsm⟩

/-- The arbitrary-target quotient property detects equality after the retained projection.
Generic retype of `HodgeLean.Foundations.Program.g32w_quotient_hom_ext` over a supplier chart
`S : SupplierChartData G` of any finite group (L4b retype unit B1).
Source: Schoen (1988), §1, p. 5 (the quotient of the power by the zero-sum coordinate group). -/
theorem g32w_quotient_hom_ext {G : Type} [Group G] [Finite G]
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
    {T : Over (Spec ↧ℂ)} (f g : W ⟶ T)
    (hfg : q ≫ f = q ≫ g) : f = g := by
  have hi : ∀ v τ, ∑ i, v i = 0 →
      supplierChart_s2_action S Y a e n v τ ≫ (q ≫ f) = q ≫ f := by
    intro v τ hv
    rw [← Category.assoc, hqinv v τ hv]
  obtain ⟨u, _, hu⟩ := hq T (q ≫ f) hi
  exact (hu f rfl).trans (hu g hfg.symm).symm

/-- Powers of a descended translation retain the coordinate square.
Generic retype of `HodgeLean.Foundations.Program.g32w_translation_power` over a supplier chart
`S : SupplierChartData G` of any finite group (L4b retype unit B1).
Source: Schoen (1988), §1, p. 5 (the translation δ on the quotient). -/
theorem g32w_translation_power {G : Type} [Group G] [Finite G]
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
      (SupplierTower.s2_coordinateAction_laws S Y a e ha1 hamul n).1, Category.id_comp]
  | succ k ih =>
    rw [pow_succ']
    change q ≫ ((End.of d ^ k).asHom ≫ d) = _
    rw [← Category.assoc, ih, Category.assoc, hd, ← Category.assoc,
      (SupplierTower.s2_coordinateAction_laws S Y a e ha1 hamul n).2]
    congr 2
    simp only [one_mul, Equiv.Perm.one_symm, Equiv.Perm.one_apply, succ_nsmul,
      Pi.add_apply, Pi.smul_apply]
    funext i
    exact add_comm _ _

end HodgeLean.Foundations.Program.SupplierTower
