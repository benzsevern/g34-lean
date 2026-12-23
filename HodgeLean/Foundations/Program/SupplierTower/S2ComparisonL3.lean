module

public import HodgeLean.Foundations.Program.SupplierTower.S2ComparisonL2
public import HodgeLean.Foundations.Program.SchoenTowerModelTransport

/-! # Supplier-chart retype of the S2 comparison L3 fibre homeomorphisms
Group-generic copy, over `S : SupplierChartData G`, of `HodgeLean.Foundations.Program.s2l3_fibre_homeomorphisms`
(`Program/S2ComparisonL3.lean`, body `s2l3_fibre_homeomorphisms_aux` in `Program/S2ComparisonL3Proofs.lean`). The
statement is the original with the substitutions (`s2_action/s2_delta ↦ supplierChart_s2_action/supplierChart_s2_delta`,
`MulAction g32p_G ↦ MulAction G`, `(S : g32p_Supplier) ↦ {G} [Group G] [Finite G] (S : SupplierChartData G)`); the body
is the original's, with its three G32-typed calls replaced by the generic copies `SupplierTower.s2l2_deck_coordinates`
(X1), `SupplierTower.retained_fibre_homeomorphisms_deck_projection` (N14) and `SupplierTower.s2v_n2b_selected_instances`
(X3a), with the original's argument lists. The other calls (`componentParametrizationHomeomorph`,
`componentParametrization_transport`, `s2v_separatedPointFibreHomeomorph`, `s2v_pullback_points_t2`) are generic and
reused. `∞` is spelled `OnePoint.infty`. L4b retype unit X3b; the original is unchanged.

Retype unit X4 adds, in the same way, `s2l3_two_point_covering_fibre` (the original wrapper
`HodgeLean.Foundations.Program.s2l3_two_point_covering_fibre` with its body `s2d_two_point_covering_fibre_aux`,
`Program/S2ComparisonL3Proofs.lean`) and `s2cv3_two_point` (wrapper in `Program/S2ComparisonV3.lean`, body
`s2cv3_two_point_aux` in `Program/S2ComparisonV3Proofs.lean`). Their bodies call `SupplierTower.s2l3_fibre_homeomorphisms`
(X3b) and `SupplierTower.s2l3_two_point_covering_fibre` in place of the G32-typed originals; the original module's
eleven private helpers `centreFibreIso` … `model_period` are copied below with their bodies, unchanged, and
`s2v_two_point_eigen_vanishing` (`Program/SchoenTowerModelTransport.lean`) is generic and reused.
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

private def centreFibreIso {B' B K : Over (Spec ↧ℂ)}
    (b : B' ⟶ B) (ι : K ⟶ B) (k : ComplexPoint K) :
    pullback (pullback.snd b ι) k ≅ pullback b (k ≫ ι) :=
  pullbackLeftPullbackSndIso b ι k

private def coverFibreIso {W E K : Over (Spec ↧ℂ)}
    (β : W ⟶ E) {B : Over (Spec ↧ℂ)} (j : B ⟶ E) (p : B ⟶ K)
    (k : ComplexPoint K) :
    s2b_coveringFibre β j p k ≅ pullback β (pullback.fst p k ≫ j) :=
  pullbackAssoc β j p k

private def changeSliceIso {W X Y B : Over (Spec ↧ℂ)}
    (β : W ⟶ B) (g : X ⟶ B) (g' : Y ⟶ B)
    (e : X ≅ Y) (he : e.hom ≫ g' = g) : pullback β g ≅ pullback β g' where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e.hom)
    (by rw [Category.assoc, he]; exact pullback.condition)
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e.inv)
    (by rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]; exact pullback.condition)
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

private def retainedFibreIso {W B' B K : Over (Spec ↧ℂ)}
    (β : W ⟶ B') (b : B' ⟶ B) (ι : K ⟶ B) (k : ComplexPoint K) :
    s2b_coveringFibre β (pullback.fst b ι) (pullback.snd b ι) k ≅
      coveringSlice β b (k ≫ ι) :=
  coverFibreIso β (pullback.fst b ι) (pullback.snd b ι) k ≪≫
    changeSliceIso β _ _ (centreFibreIso b ι k) (by simp [centreFibreIso])

private def pointIso {X Y : Over (Spec ↧ℂ)} (e : X ≅ Y) :
    ComplexPoint X ≃ₜ ComplexPoint Y where
  toFun := Point.map e.hom
  invFun := Point.map e.inv
  left_inv z := by
    change (z ≫ e.hom) ≫ e.inv = z
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv z := by
    change (z ≫ e.inv) ≫ e.hom = z
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  continuous_toFun := (Point.continuousMap e.hom).continuous
  continuous_invFun := (Point.continuousMap e.inv).continuous

private theorem pointIso_apply {X Y : Over (Spec ↧ℂ)} (e : X ≅ Y)
    (z : ComplexPoint X) : pointIso e z = Point.map e.hom z := rfl

private theorem centreFibreIso_projection {B' B K : Over (Spec ↧ℂ)}
    (b : B' ⟶ B) (ι : K ⟶ B) (k : ComplexPoint K) :
    (centreFibreIso b ι k).hom ≫ pullback.fst b (k ≫ ι) =
      pullback.fst (pullback.snd b ι) k ≫ pullback.fst b ι := by
  simp [centreFibreIso]

private theorem retainedFibreIso_projection {W B' B K : Over (Spec ↧ℂ)}
    (β : W ⟶ B') (b : B' ⟶ B) (ι : K ⟶ B) (k : ComplexPoint K) :
    (retainedFibreIso β b ι k).hom ≫ sliceProjection β b (k ≫ ι) =
      s2c_coveringFibreProjection β (pullback.fst b ι) (pullback.snd b ι) k ≫
        (centreFibreIso b ι k).hom := by
  apply (cancel_mono (centreFibreIso b ι k).inv).mp
  apply pullback.hom_ext <;>
    simp [retainedFibreIso, coverFibreIso, changeSliceIso, sliceProjection,
      s2c_coveringFibreProjection, s2b_toExceptional, Category.assoc]

private theorem retainedFibreIso_deck {W B' B K : Over (Spec ↧ℂ)}
    (β : W ⟶ B') (b : B' ⟶ B) (ι : K ⟶ B) (k : ComplexPoint K)
    (d : W ⟶ W) (hd : d ≫ β = β) :
    s2c_coveringFibreDeck β (pullback.fst b ι) (pullback.snd b ι) d hd k ≫
        (retainedFibreIso β b ι k).hom =
      (retainedFibreIso β b ι k).hom ≫ sliceDeck β b (k ≫ ι) d hd := by
  apply pullback.hom_ext
  · simp [retainedFibreIso, coverFibreIso, changeSliceIso, sliceDeck,
      s2c_coveringFibreDeck, s2b_preimageDeck, s2b_toExceptional, s2b_toCover]
  · apply (cancel_mono (centreFibreIso b ι k).inv).mp
    apply pullback.hom_ext <;>
      simp [retainedFibreIso, coverFibreIso, changeSliceIso, sliceDeck,
        s2c_coveringFibreDeck, s2b_preimageDeck, s2b_toExceptional,
        Category.assoc]

private theorem model_iterate (m a : ℕ) (c : ℂ) (hc : c ≠ 0)
    (n : ℕ) (l : ZMod (Nat.gcd m a)) (z : OnePoint ℂ) :
    (s2c_twoPointDeck m a c hc)^[n] (l, z) =
      (l + n, Option.map (fun w : ℂ => c ^ n * w) z) := by
  induction n with
  | zero => cases z <;> simp [s2c_twoPointDeck]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Prod.ext
    · change l + (n : ZMod (Nat.gcd m a)) + 1 = l + (n + 1 : ℕ)
      simp only [Nat.cast_add, Nat.cast_one, add_assoc]
    · cases z with
      | infty => rfl
      | coe z =>
        change ((c * (c ^ n * z) : ℂ) : OnePoint ℂ) = ((c ^ (n + 1) * z : ℂ) : OnePoint ℂ)
        rw [pow_succ']; congr 1; ring

private theorem model_period (m a : ℕ) (c : ℂ) (hc : c ≠ 0) (h : c ^ m = 1)
    (z : s2c_twoPointFibre m a) : (s2c_twoPointDeck m a c hc)^[m] z = z := by
  obtain ⟨l, z⟩ := z
  rw [model_iterate, h, (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_left m a)]
  cases z <;> simp


/-- S2 comparison L3 fibre homeomorphisms: over a point on exactly the two selected branch transforms of the `i`-th
blowup stage, the covering slice of the next stage is homeomorphic to the labelled model `componentModel m α` and the
exceptional slice to `ℙ¹`, intertwining the deck transformation with `deck m α c` (`c^m = 1`, the deck of order exactly
`m`) and the slice projection with `projection m α c`, with the two branch transforms over `0` and `∞`. Source: Schoen,
Compositio Math. 65 (1988), Lemmas 2.4–2.5, printed pp. 14–15 (citation not checked against the text);
Barth–Hulek–Peters–Van de Ven, Compact Complex Surfaces, 2nd ed. (2004), §III.5 (citation not checked against the text);
Esnault–Viehweg, Lectures on Vanishing Theorems (1992), §3 (citation not checked against the text). Generic retype of
`HodgeLean.Foundations.Program.s2l3_fibre_homeomorphisms` over a supplier chart `S : SupplierChartData G` of any finite
group (L4b retype unit X3b). -/
theorem s2l3_fibre_homeomorphisms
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
    ∃ (u : ComplexPoint F ≃ₜ componentModel S.m α)
      (v : ComplexPoint E ≃ₜ OnePoint ℂ) (c : ℂ) (hc : c ≠ 0),
      (∀ z, u (Point.map (sliceDeck β (b i) x (d i.succ) (hd i.succ)) z) =
        deck S.m α c hc (u z)) ∧
      (∀ z, v (Point.map P z) = projection S.m α c (u z)) ∧
      (∀ z, ((Point.map A z).left (IsLocalRing.closedPoint ℂ) ∈
        (D i.succ ⟨2 * i.val, by omega⟩).support ↔ v z = ((0 : ℂ) : OnePoint ℂ))) ∧
      (∀ z, ((Point.map A z).left (IsLocalRing.closedPoint ℂ) ∈
        (D i.succ ⟨2 * i.val + 1, by omega⟩).support ↔ v z = (OnePoint.infty : OnePoint ℂ))) ∧
      orderOf (End.of (sliceDeck β (b i) x (d i.succ) (hd i.succ))) = S.m ∧
      c ^ S.m = 1 := by
  obtain ⟨j, v, c, hc, hperiod, hj, hex, hdeck, hproj, hzero, hinfty⟩ :=
    SupplierTower.s2l2_deck_coordinates S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i x hx₁ hx₂ havoid
  obtain ⟨_, _, _, _, _, _, _, _, hord, _⟩ :=
    SupplierTower.retained_fibre_homeomorphisms_deck_projection S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i x hx₁ hx₂ havoid
  have hm : 0 < S.m := by have := S.three_le; omega
  let α := (supplier_chart_exponents S)[σ ⟨2 * i.val, by omega⟩]
  let β := s2b_normalizationMap (B i.succ) (η i.succ)
  let F := coveringSlice β (b i) x
  obtain ⟨hnormproj, hfinite⟩ := SupplierTower.s2v_n2b_selected_instances S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i
  haveI := hnormproj
  haveI := hfinite
  haveI : T2Space (ComplexPoint (exceptionalSlice (b i) x)) :=
    (s2v_separatedPointFibreHomeomorph (b i) x).isEmbedding.t2Space
  haveI : T2Space (ComplexPoint F) :=
    s2v_pullback_points_t2 β (pullback.fst (b i) x)
  let u := (componentParametrizationHomeomorph S.m α hm F j hj hex).symm
  obtain ⟨hD, hP⟩ := componentParametrization_transport S.m α hm F
    (exceptionalSlice (b i) x) j hj hex
    (sliceDeck β (b i) x (d i.succ) (hd i.succ))
    (sliceProjection β (b i) x) v c hc hdeck hproj
  exact ⟨u, v, c, hc, hD, hP, hzero, hinfty, hord, hperiod⟩

/-- S2 comparison L3 two-point covering fibre: at a point `k` of the centre of the `i`-th blowup that lies on no other
branch transform, the covering fibre over `k` of the exceptional divisor is homeomorphic to the two-point model
`s2c_twoPointFibre m α` (`gcd(m, α)` labelled spheres), intertwining the deck with `s2c_twoPointDeck m α c` (`c^m = 1`,
period `m`) and the projection with `s2c_twoPointProjection m α c`, and the exceptional line over `k` is `ℙ¹` with the
two branch transforms over `0` and `∞`. Source: Schoen, Compositio Math. 65 (1988), Lemma 2.5, printed p. 15 (citation
not checked against the text); G32 v0.16, Lemma 4.3 (citation not checked against the text). Generic retype of
`HodgeLean.Foundations.Program.s2l3_two_point_covering_fibre` (body `s2d_two_point_covering_fibre_aux`) over a supplier
chart `S : SupplierChartData G` of any finite group (L4b retype unit X4). -/
theorem s2l3_two_point_covering_fibre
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
    (i : Fin r) :
    let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let K := s2c_subscheme (B i.castSucc) I
    let kι := s2c_subschemeι (B i.castSucc) I
    let E := s2c_exceptional (b i) I
    let j : E ⟶ B i.succ := pullback.fst (b i) kι
    let p : E ⟶ K := pullback.snd (b i) kι
    let β := s2b_normalizationMap (B i.succ) (η i.succ)
    ∀ k : ComplexPoint K,
      (∀ t : Fin (2 * r), t.val ≠ 2 * i.val → t.val ≠ 2 * i.val + 1 →
        (Point.map kι k).left.base (IsLocalRing.closedPoint ℂ) ∉
          (D i.castSucc t).support) →
      let α := (supplier_chart_exponents S)[σ ⟨2 * i.val, by omega⟩]
      ∃ (c : ℂ) (hc : c ≠ 0)
        (u : ComplexPoint (s2b_coveringFibre β j p k) ≃ₜ s2c_twoPointFibre S.m α)
        (v : ComplexPoint (pullback p k) ≃ₜ OnePoint ℂ),
        c ^ S.m = 1 ∧
        (∀ x, u (Point.map (s2c_coveringFibreDeck β j p (d i.succ) (hd i.succ) k) x) =
          s2c_twoPointDeck S.m α c hc (u x)) ∧
        (∀ x, v (Point.map (s2c_coveringFibreProjection β j p k) x) =
          s2c_twoPointProjection S.m α c (u x)) ∧
        (∀ x : s2c_twoPointFibre S.m α,
          (s2c_twoPointDeck S.m α c hc)^[S.m] x = x) ∧
        (∀ x : ComplexPoint (pullback p k),
          (Point.map (pullback.fst p k ≫ j) x).left.base (IsLocalRing.closedPoint ℂ) ∈
            (D i.succ ⟨2 * i.val, by omega⟩).support ↔ v x = (0 : ℂ)) ∧
        (∀ x : ComplexPoint (pullback p k),
          (Point.map (pullback.fst p k ≫ j) x).left.base (IsLocalRing.closedPoint ℂ) ∈
            (D i.succ ⟨2 * i.val + 1, by omega⟩).support ↔ v x = (OnePoint.infty : OnePoint ℂ)) := by
  dsimp only
  dsimp only [s2c_exceptional]
  intro k havoid
  let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let ι := s2c_subschemeι (B i.castSucc) I
  let x := Point.map ι k
  have hx : x.left (IsLocalRing.closedPoint ℂ) ∈ I.support := by
    exact (Scheme.IdealSheafData.range_subschemeι I).le
      ⟨k.left (IsLocalRing.closedPoint ℂ), rfl⟩
  have hxs : x.left (IsLocalRing.closedPoint ℂ) ∈
      (D i.castSucc ⟨2 * i.val, by omega⟩).support ∧
      x.left (IsLocalRing.closedPoint ℂ) ∈
      (D i.castSucc ⟨2 * i.val + 1, by omega⟩).support := by
    dsimp only [I] at hx
    rw [Scheme.IdealSheafData.support_sup] at hx
    exact hx
  obtain ⟨u, v, c, hc, hu, hv, hz, hi, hord, hphase⟩ :=
    SupplierTower.s2l3_fibre_homeomorphisms S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i x hxs.1 hxs.2 havoid
  let β := s2b_normalizationMap (B i.succ) (η i.succ)
  let eE := centreFibreIso (b i) ι k
  let eF := retainedFibreIso β (b i) ι k
  refine ⟨c, hc, (pointIso eF).trans u, (pointIso eE).trans v, hphase, ?_, ?_,
    model_period S.m _ c hc hphase, ?_, ?_⟩
  · intro z
    change u ((z ≫ _) ≫ eF.hom) = _
    rw [Category.assoc, retainedFibreIso_deck]
    simpa only [Homeomorph.trans_apply, pointIso_apply, Point.map, Category.assoc,
      eF, β, x, ι, I] using hu (Point.map eF.hom z)
  · intro z
    change v ((z ≫ _) ≫ eE.hom) = _
    rw [Category.assoc, ← retainedFibreIso_projection]
    simpa only [Homeomorph.trans_apply, pointIso_apply, Point.map, Category.assoc,
      eF, β, x, ι, I] using hv (Point.map eF.hom z)
  · intro z
    have hpoint : Point.map (pullback.fst (b i) x) (Point.map eE.hom z) =
        Point.map (pullback.fst (pullback.snd (b i) ι) k ≫ pullback.fst (b i) ι) z := by
      simpa only [Point.map, Category.assoc, eE, x] using
        congrArg (fun f => z ≫ f) (centreFibreIso_projection (b i) ι k)
    have hh := hz (Point.map eE.hom z)
    rw [hpoint] at hh
    exact hh
  · intro z
    have hpoint : Point.map (pullback.fst (b i) x) (Point.map eE.hom z) =
        Point.map (pullback.fst (pullback.snd (b i) ι) k ≫ pullback.fst (b i) ι) z := by
      simpa only [Point.map, Category.assoc, eE, x] using
        congrArg (fun f => z ≫ f) (centreFibreIso_projection (b i) ι k)
    have hh := hi (Point.map eE.hom z)
    rw [hpoint] at hh
    exact hh

/-- V3 retained two-point vanishing: at a point `k` of the centre of the `i`-th blowup on no other branch transform,
every singular cohomology class of the covering fibre over `k` on which the deck acts by a primitive `m`-th root of
unity is zero, in every degree. Source: Schoen, Compositio Math. 65 (1988), Lemma 2.5, printed p. 15 (citation not
checked against the text); Hartshorne, Algebraic Geometry (1977), §III.8 and §III.11 (citation not checked against
the text); G32 v0.16, Lemma 4.3 (citation not checked against the text). Generic retype of
`HodgeLean.Foundations.Program.s2cv3_two_point` (body `s2cv3_two_point_aux`) over a supplier chart
`S : SupplierChartData G` of any finite group (L4b retype unit X4). -/
theorem s2cv3_two_point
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
    (i : Fin r) :
    let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let K := s2c_subscheme (B i.castSucc) I
    let kι := s2c_subschemeι (B i.castSucc) I
    let E := s2c_exceptional (b i) I
    let j : E ⟶ B i.succ := pullback.fst (b i) kι
    let p : E ⟶ K := pullback.snd (b i) kι
    let β := s2b_normalizationMap (B i.succ) (η i.succ)
    ∀ k : ComplexPoint K,
      (∀ t : Fin (2 * r), t.val ≠ 2 * i.val → t.val ≠ 2 * i.val + 1 →
        (Point.map kι k).left.base (IsLocalRing.closedPoint ℂ) ∉
          (D i.castSucc t).support) →
      ∀ (ζ : ℂ), IsPrimitiveRoot ζ S.m → ∀ (n : ℕ)
        (v : AlgebraicTopology.Singular.Cohomology ℂ
          (s2c_points.obj (s2b_coveringFibre β j p k)) n),
        AlgebraicTopology.Singular.cohomologyMap ℂ n
          (s2c_points.map (s2c_coveringFibreDeck β j p (d i.succ) (hd i.succ) k)) v = ζ • v → v = 0 := by
  dsimp only
  intro k hk ζ hζ n v hv
  obtain ⟨c, hc, u, _, _, hu, _⟩ := SupplierTower.s2l3_two_point_covering_fibre S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i k hk
  have ha := hexp (σ ⟨2 * i.val, by omega⟩)
  exact s2v_two_point_eigen_vanishing S.m _ (by omega)
    (Nat.not_dvd_of_pos_of_lt ha.1 ha.2) c hc u _ hu ζ hζ n v hv

end HodgeLean.Foundations.Program.SupplierTower

#print axioms HodgeLean.Foundations.Program.SupplierTower.s2l3_fibre_homeomorphisms
#print axioms HodgeLean.Foundations.Program.SupplierTower.s2l3_two_point_covering_fibre
#print axioms HodgeLean.Foundations.Program.SupplierTower.s2cv3_two_point
