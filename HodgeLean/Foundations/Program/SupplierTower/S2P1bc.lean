module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.RetainedFinalOrientation
public import HodgeLean.Foundations.Program.SchoenCycleC1DeckHelpers
public import HodgeLean.Foundations.Library.QuotientDuality.LocalAlgebraicOrientation
public import HodgeLean.Foundations.Library.QuotientDuality.LocalCompactComplexHomologyBound
public import HodgeLean.Foundations.Library.QuotientDuality.LocalCompactDetection
public import HodgeLean.Foundations.Library.QuotientDuality.LocalCompactGluing
public import HodgeLean.Foundations.Library.QuotientDuality.LocalOpenHomologyCompactBound
public import HodgeLean.Foundations.Library.QuotientDuality.LocalOrientationNaturality
public import HodgeLean.Foundations.Library.QuotientDuality.RetainedLocalTrace
public import HodgeLean.Foundations.Library.Singular.Cup

/-! # Supplier-chart retype of the S2 P1b and P1c retained deck traces (L4b retype unit O9)
Group-generic copies, over `S : SupplierChartData G`, of `s2e_chain_deck_trace_pairing` (`Program.S2P1bc`) and of
`g32n_selected_joint_traces` (`G32Native.SelectedTowerAdjoint`), which are stated over `g32p_Supplier`. The G32-typed
supplier `retained_modification_degree_one` is replaced by its `SupplierTower` copy (unit O8), and the two private
generic helpers of `Program.S2P1bc` are copied as public lemmas in the namespace `SupplierTower.S2P1bc`. The originals
are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Foundations.Analytic
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.QuotientDuality

namespace S2P1bc

/-- Two classes on a compact complex scheme whose local orientations agree with one coherent orientation are equal
(copy of the private helper of `Program.S2P1bc`).
Source: Bredon, Sheaf Theory, 2nd ed. (1997), Ch. V, §9; Hatcher, Algebraic Topology (2002), §3.3, Lemma 3.27. -/
theorem compact_scheme_orientation_unique
    (X : Over (Spec ↧ℂ)) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [CompactSpace (ComplexPoint X)] (n : ℕ)
    (o : LocalRationalOrientation (TopCat.of (ComplexPoint X)) n)
    (c d : Homology ℚ (TopCat.of (ComplexPoint X)) n)
    (hc : ∀ x, localOrientation _ n c x = o.generator x)
    (hd : ∀ x, localOrientation _ n d x = o.generator x) : c = d := by
  letI : T2Space (ComplexPoint X) := f4_t2Space X
  obtain ⟨N, hN⟩ := compact_complex_open_homology_bound X
  have hdet := compact_detection_of_uniform_bound (TopCat.of (ComplexPoint X)) n (N + 1)
    (fun x i hi => o.vanishes x i (by omega))
    (fun A hA i hi => open_homology_compact_support_bound
      (TopCat.of (ComplexPoint X)) N hN A hA i hi)
  obtain ⟨z, hz, hu⟩ := fundamental_class_of_compact_detection
    (TopCat.of (ComplexPoint X)) n o hdet
  exact (hu c hc).trans (hu d hd).symm

/-- A finite-order automorphism of a compact integral complex scheme preserves the complex-normalized trace
(copy of the private helper of `Program.S2P1bc`).
Source: Bredon, Sheaf Theory, 2nd ed. (1997), Ch. V, §9; Hatcher, Algebraic Topology (2002), §3.2. -/
theorem scheme_deck_trace
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [CompactSpace (ComplexPoint X)]
    (d : ℕ) (o : LocalRationalOrientation (TopCat.of (ComplexPoint X)) (2 * d))
    (c : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * d))
    (hc : ∀ x, localOrientation _ (2 * d) c x = o.generator x)
    (hnorm : ∀ (x : ComplexPoint X)
      (E : OpenPartialHomeomorph (ComplexPoint X) (Fin d → ℂ)) (hx : x ∈ E.source),
      (∀ i, (f4_analytification X).IsHolFun (fun y : E.source => E y i)) →
      localOrientation _ (2 * d) c x = localClassOfChart d E x hx)
    (f : X ⟶ X) (m : ℕ) (hm : 0 < m) (hpow : End.of f ^ m = 1) :
    ∀ u, orientationIntegral (TopCat.of (ComplexPoint X)) (2 * d) c
      (cohomologyMap ℚ (2 * d) (TopCat.ofHom (Point.continuousMap f)) u) =
      orientationIntegral (TopCat.of (ComplexPoint X)) (2 * d) c u := by
  obtain ⟨H, hH, hpres⟩ := finite_order_preserves_normalized_orientation
    X d o c hc (fun x E hx hh => (hc x).symm.trans (hnorm x E hx hh)) f m hm hpow
  have hmap : TopCat.ofHom (Point.continuousMap f) =
      TopCat.ofHom ⟨H, H.continuous⟩ := by
    apply TopCat.ext
    intro x
    exact (hH x).symm
  have hfix : homologyMap ℚ (2 * d) (TopCat.ofHom (Point.continuousMap f)) c = c := by
    apply compact_scheme_orientation_unique X (2 * d) o _ c ?_ hc
    intro y
    obtain ⟨x, rfl⟩ := H.surjective y
    rw [hmap]
    have hn := localOrientation_map
      (X := TopCat.of (ComplexPoint X)) (Y := TopCat.of (ComplexPoint X))
      (2 * d) x (H x) (pointComplementHomeomorphPairMap H x) c
    change relativeHomologyMap ℚ (2 * d) (pointComplementHomeomorphPairMap H x)
      (localOrientation (TopCat.of (ComplexPoint X)) (2 * d) c x) =
      localOrientation (TopCat.of (ComplexPoint X)) (2 * d)
        (homologyMap ℚ (2 * d) (TopCat.ofHom ⟨H, H.continuous⟩) c) (H x) at hn
    rw [hc x] at hn
    exact hn.symm.trans (hpres x)
  intro u
  change cohomologyEquivDualHomology ℚ _ _ (cohomologyMap ℚ _ _ u) c = _
  rw [cohomologyEquivDualHomology_cohomologyMap, hfix]
  rfl

end S2P1bc

/-- Both retained deck maps preserve the same complex-normalized traces and cup pairings, and the total modification
has geometric degree one for those classes.
Source: Bredon, Sheaf Theory, 2nd ed. (1997), Ch. V, §9; Hatcher, Algebraic Topology (2002), §3.2;
G34 v1.5, §4.1, lem:schoenR. -/
theorem s2e_chain_deck_trace_pairing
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
      e (rot t) = Multiplicative.ofAdd ((supplier_chart_exponents S)[t.val]'(t.isLt) : ZMod S.m))
    (hy : Function.Injective (fun t => Point.map p₀ (eY (y t))))
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ t, Point.map p₀ (eY z) = Point.map p₀ (eY (y t)))
    (hexp : ∀ t : Fin (supplier_chart_exponents S).length, 0 < (supplier_chart_exponents S)[t.val]'(t.isLt) ∧
      (supplier_chart_exponents S)[t.val]'(t.isLt) < S.m)
    (hpair : ∀ i : Fin r,
      (supplier_chart_exponents S)[(σ ⟨2 * i.val, RetainedFinalComplexWeightedChart.evenIndexBound i⟩).val]'(Fin.isLt _) +
      (supplier_chart_exponents S)[(σ ⟨2 * i.val + 1, RetainedFinalComplexWeightedChart.oddIndexBound i⟩).val]'(Fin.isLt _) = S.m)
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
      (D i.castSucc t) (D i.castSucc ⟨2 * i.val, RetainedFinalComplexWeightedChart.evenIndexBound i⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, RetainedFinalComplexWeightedChart.oddIndexBound i⟩))
    (hcartier : ∀ (i : Fin r) (x : (B i.succ).left),
      let I := D i.castSucc ⟨2 * i.val, RetainedFinalComplexWeightedChart.evenIndexBound i⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, RetainedFinalComplexWeightedChart.oddIndexBound i⟩
      ∃ U : (B i.succ).left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap (b i).left).ideal U) ≃ₗ[Γ((B i.succ).left, U)]
          Γ((B i.succ).left, U)))
    (hblowup : ∀ (i : Fin r) (T : Over (Spec ↧ℂ)) (f : T ⟶ B i.castSucc),
      let I := D i.castSucc ⟨2 * i.val, RetainedFinalComplexWeightedChart.evenIndexBound i⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, RetainedFinalComplexWeightedChart.oddIndexBound i⟩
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
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eFinal : s2b_normalizationOver (B (Fin.last r)) (η (Fin.last r)) ≅ W)
    : ∃ (o : LocalRationalOrientation (TopCat.of (ComplexPoint W)) (2 * (h + 1)))
      (o₀ : LocalRationalOrientation (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)))
      (c : Homology ℚ (TopCat.of (ComplexPoint W)) (2 * (h + 1)))
      (c₀ : Homology ℚ (TopCat.of (ComplexPoint W₀)) (2 * (h + 1))),
      (∀ x, localOrientation (TopCat.of (ComplexPoint W)) (2 * (h + 1)) c x = o.generator x) ∧
      (∀ x, localOrientation (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)) c₀ x = o₀.generator x) ∧
      (∀ (x : ComplexPoint W)
        (E : OpenPartialHomeomorph (ComplexPoint W) (Fin (h + 1) → ℂ))
        (hx : x ∈ E.source),
        (∀ j, (f4_analytification W).IsHolFun (fun y : E.source => E y j)) →
        localOrientation (TopCat.of (ComplexPoint W)) (2 * (h + 1)) c x =
          localClassOfChart (h + 1) E x hx) ∧ (∀ (x : ComplexPoint W₀)
        (E : OpenPartialHomeomorph (ComplexPoint W₀) (Fin (h + 1) → ℂ))
        (hx : x ∈ E.source),
        (∀ j, (f4_analytification W₀).IsHolFun (fun y : E.source => E y j)) →
        localOrientation (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)) c₀ x =
          localClassOfChart (h + 1) E x hx) ∧
      homologyMap ℚ (2 * (h + 1))
        (TopCat.ofHom (Point.continuousMap (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)))) c = c₀ ∧
      (∀ u, orientationIntegral (TopCat.of (ComplexPoint W)) (2 * (h + 1)) c
        (cohomologyMap ℚ (2 * (h + 1))
          (TopCat.ofHom (Point.continuousMap (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)))) u) = orientationIntegral (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)) c₀ u) ∧
      (∀ u, orientationIntegral (TopCat.of (ComplexPoint W)) (2 * (h + 1)) c
        (cohomologyMap ℚ (2 * (h + 1)) (TopCat.ofHom (Point.continuousMap (eFinal.inv ≫ d (Fin.last r) ≫ eFinal.hom))) u) =
        orientationIntegral (TopCat.of (ComplexPoint W)) (2 * (h + 1)) c u) ∧
      (∀ u, orientationIntegral (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)) c₀
        (cohomologyMap ℚ (2 * (h + 1)) (TopCat.ofHom (Point.continuousMap d₀)) u) =
        orientationIntegral (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)) c₀ u) ∧
      (∀ (u v : Cohomology ℚ (TopCat.of (ComplexPoint W)) (h + 1)),
        orientationIntegral (TopCat.of (ComplexPoint W)) (2 * (h + 1)) c
          (HodgeLean.Foundations.Singular.cup (TopCat.of (ComplexPoint W)) (by omega)
            (cohomologyMap ℚ (h + 1) (TopCat.ofHom (Point.continuousMap (eFinal.inv ≫ d (Fin.last r) ≫ eFinal.hom))) u)
            (cohomologyMap ℚ (h + 1) (TopCat.ofHom (Point.continuousMap (eFinal.inv ≫ d (Fin.last r) ≫ eFinal.hom))) v)) =
        orientationIntegral (TopCat.of (ComplexPoint W)) (2 * (h + 1)) c
          (HodgeLean.Foundations.Singular.cup (TopCat.of (ComplexPoint W)) (by omega) u v)) ∧
      (∀ (u v : Cohomology ℚ (TopCat.of (ComplexPoint W₀)) (h + 1)),
        orientationIntegral (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)) c₀
          (HodgeLean.Foundations.Singular.cup (TopCat.of (ComplexPoint W₀)) (by omega)
            (cohomologyMap ℚ (h + 1) (TopCat.ofHom (Point.continuousMap d₀)) u)
            (cohomologyMap ℚ (h + 1) (TopCat.ofHom (Point.continuousMap d₀)) v)) =
        orientationIntegral (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)) c₀
          (HodgeLean.Foundations.Singular.cup (TopCat.of (ComplexPoint W₀)) (by omega) u v)) := by
  obtain ⟨o, o₀, c, c₀, hc, hc₀, hchart, hchart₀, hdegree, htrace⟩ :=
    SupplierTower.retained_modification_degree_one S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder W eFinal
  have hm : 0 < S.m := by have hm := S.three_le; omega
  have hpow := s2e_c1_transport_generator_order eFinal.symm
    (d (Fin.last r)) S.m (horder (Fin.last r))
  have he : eW.inv ≫ d 0 ≫ eW.hom = d₀ := by
    rw [hdinit, eW.inv_hom_id_assoc]
  have hpow₀ := s2e_c1_transport_generator_order eW.symm (d 0) S.m (horder 0)
  change End.of (eW.inv ≫ d 0 ≫ eW.hom) ^ S.m = 1 at hpow₀
  rw [he] at hpow₀
  have ht := S2P1bc.scheme_deck_trace W (h + 1) o c hc hchart
    (eFinal.inv ≫ d (Fin.last r) ≫ eFinal.hom) S.m hm hpow
  have ht₀ := S2P1bc.scheme_deck_trace W₀ (h + 1) o₀ c₀ hc₀ hchart₀ d₀ S.m hm hpow₀
  refine ⟨o, o₀, c, c₀, hc, hc₀, hchart, hchart₀, hdegree, htrace, ht, ht₀, ?_, ?_⟩
  · intro u v
    rw [← HodgeLean.Foundations.Singular.cohomologyMap_cup]
    exact ht _
  · intro u v
    rw [← HodgeLean.Foundations.Singular.cohomologyMap_cup]
    exact ht₀ _

/-- Retain all joint trace witnesses while changing the displayed middle degree.
Source: Schoen, Compositio Mathematica 65 (1988), pp. 15–18; G34 v1.5, §4.1, lem:schoenR. -/
theorem g32n_selected_joint_traces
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
      e (rot t) = Multiplicative.ofAdd ((supplier_chart_exponents S)[t.val]'(t.isLt) : ZMod S.m))
    (hy : Function.Injective (fun t => Point.map p₀ (eY (y t))))
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ t, Point.map p₀ (eY z) = Point.map p₀ (eY (y t)))
    (hexp : ∀ t : Fin (supplier_chart_exponents S).length, 0 < (supplier_chart_exponents S)[t.val]'(t.isLt) ∧
      (supplier_chart_exponents S)[t.val]'(t.isLt) < S.m)
    (hpair : ∀ i : Fin r,
      (supplier_chart_exponents S)[(σ ⟨2 * i.val, RetainedFinalComplexWeightedChart.evenIndexBound i⟩).val]'(Fin.isLt _) +
      (supplier_chart_exponents S)[(σ ⟨2 * i.val + 1, RetainedFinalComplexWeightedChart.oddIndexBound i⟩).val]'(Fin.isLt _) = S.m)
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
      (D i.castSucc t) (D i.castSucc ⟨2 * i.val, RetainedFinalComplexWeightedChart.evenIndexBound i⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, RetainedFinalComplexWeightedChart.oddIndexBound i⟩))
    (hcartier : ∀ (i : Fin r) (x : (B i.succ).left),
      let I := D i.castSucc ⟨2 * i.val, RetainedFinalComplexWeightedChart.evenIndexBound i⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, RetainedFinalComplexWeightedChart.oddIndexBound i⟩
      ∃ U : (B i.succ).left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap (b i).left).ideal U) ≃ₗ[Γ((B i.succ).left, U)]
          Γ((B i.succ).left, U)))
    (hblowup : ∀ (i : Fin r) (T : Over (Spec ↧ℂ)) (f : T ⟶ B i.castSucc),
      let I := D i.castSucc ⟨2 * i.val, RetainedFinalComplexWeightedChart.evenIndexBound i⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, RetainedFinalComplexWeightedChart.oddIndexBound i⟩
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
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eFinal : s2b_normalizationOver (B (Fin.last r)) (η (Fin.last r)) ≅ W)
    (n : ℕ) (hn : h + 1 = n)
    : ∃ (o : LocalRationalOrientation (TopCat.of (ComplexPoint W)) (2 * n))
      (o₀ : LocalRationalOrientation (TopCat.of (ComplexPoint W₀)) (2 * n))
      (c : Homology ℚ (TopCat.of (ComplexPoint W)) (2 * n))
      (c₀ : Homology ℚ (TopCat.of (ComplexPoint W₀)) (2 * n)),
      (∀ x, localOrientation (TopCat.of (ComplexPoint W)) (2 * n) c x = o.generator x) ∧
      (∀ x, localOrientation (TopCat.of (ComplexPoint W₀)) (2 * n) c₀ x = o₀.generator x) ∧
      (∀ (x : ComplexPoint W)
        (E : OpenPartialHomeomorph (ComplexPoint W) (Fin n → ℂ))
        (hx : x ∈ E.source),
        (∀ j, (f4_analytification W).IsHolFun (fun y : E.source => E y j)) →
        localOrientation (TopCat.of (ComplexPoint W)) (2 * n) c x =
          localClassOfChart n E x hx) ∧ (∀ (x : ComplexPoint W₀)
        (E : OpenPartialHomeomorph (ComplexPoint W₀) (Fin n → ℂ))
        (hx : x ∈ E.source),
        (∀ j, (f4_analytification W₀).IsHolFun (fun y : E.source => E y j)) →
        localOrientation (TopCat.of (ComplexPoint W₀)) (2 * n) c₀ x =
          localClassOfChart n E x hx) ∧
      homologyMap ℚ (2 * n)
        (TopCat.ofHom (Point.continuousMap (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)))) c = c₀ ∧
      (∀ u, orientationIntegral (TopCat.of (ComplexPoint W)) (2 * n) c
        (cohomologyMap ℚ (2 * n)
          (TopCat.ofHom (Point.continuousMap (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)))) u) = orientationIntegral (TopCat.of (ComplexPoint W₀)) (2 * n) c₀ u) ∧
      (∀ u, orientationIntegral (TopCat.of (ComplexPoint W)) (2 * n) c
        (cohomologyMap ℚ (2 * n) (TopCat.ofHom (Point.continuousMap (eFinal.inv ≫ d (Fin.last r) ≫ eFinal.hom))) u) =
        orientationIntegral (TopCat.of (ComplexPoint W)) (2 * n) c u) ∧
      (∀ u, orientationIntegral (TopCat.of (ComplexPoint W₀)) (2 * n) c₀
        (cohomologyMap ℚ (2 * n) (TopCat.ofHom (Point.continuousMap d₀)) u) =
        orientationIntegral (TopCat.of (ComplexPoint W₀)) (2 * n) c₀ u) ∧
      (∀ (u v : Cohomology ℚ (TopCat.of (ComplexPoint W)) n),
        orientationIntegral (TopCat.of (ComplexPoint W)) (2 * n) c
          (HodgeLean.Foundations.Singular.cup (TopCat.of (ComplexPoint W)) (by omega)
            (cohomologyMap ℚ n (TopCat.ofHom (Point.continuousMap (eFinal.inv ≫ d (Fin.last r) ≫ eFinal.hom))) u)
            (cohomologyMap ℚ n (TopCat.ofHom (Point.continuousMap (eFinal.inv ≫ d (Fin.last r) ≫ eFinal.hom))) v)) =
        orientationIntegral (TopCat.of (ComplexPoint W)) (2 * n) c
          (HodgeLean.Foundations.Singular.cup (TopCat.of (ComplexPoint W)) (by omega) u v)) ∧
      (∀ (u v : Cohomology ℚ (TopCat.of (ComplexPoint W₀)) n),
        orientationIntegral (TopCat.of (ComplexPoint W₀)) (2 * n) c₀
          (HodgeLean.Foundations.Singular.cup (TopCat.of (ComplexPoint W₀)) (by omega)
            (cohomologyMap ℚ n (TopCat.ofHom (Point.continuousMap d₀)) u)
            (cohomologyMap ℚ n (TopCat.ofHom (Point.continuousMap d₀)) v)) =
        orientationIntegral (TopCat.of (ComplexPoint W₀)) (2 * n) c₀
          (HodgeLean.Foundations.Singular.cup (TopCat.of (ComplexPoint W₀)) (by omega) u v)) := by
  subst n
  exact SupplierTower.s2e_chain_deck_trace_pairing S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder W eFinal

end HodgeLean.Foundations.Program.SupplierTower
