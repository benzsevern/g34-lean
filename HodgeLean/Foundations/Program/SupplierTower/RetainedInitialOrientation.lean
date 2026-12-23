module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.RetainedModificationOpen
public import HodgeLean.Foundations.Program.SupplierTower.RetainedCoordinatePointAction
public import HodgeLean.Foundations.Program.SupplierTower.RetainedFinalLocallyOriented
public import HodgeLean.Foundations.Program.SupplierTower.RetainedCoordinateOrbits
public import HodgeLean.Foundations.Library.QuotientDuality.LocalAlgebraicOrbitOrientation
public import HodgeLean.Foundations.Library.QuotientDuality.LocalOrientationTransport
public import HodgeLean.Foundations.Library.QuotientDuality.LocalBasisTransport
public import HodgeLean.Foundations.Library.QuotientDuality.LocalComplexNormalization
public import HodgeLean.Foundations.Library.QuotientDuality.LocalTrace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeLean.Adapters.AbelianPower

/-! # Supplier-chart retype of the retained initial orientation layer (L4b retype unit O7)
Group-generic copies, over `S : SupplierChartData G`, of `retained_initial_coherent_orientation`
(`QuotientDuality.RetainedInitialOrientation`), `retained_isomorphic_quotient_orientation`
(`QuotientDuality.RetainedZeroTowerOrientation`) and `retained_initial_normalized_trace`
(`QuotientDuality.RetainedLocalTrace`), which are stated over `g32p_Supplier`. The G32-typed suppliers are replaced by
their `SupplierTower` copies (units O2, O4, O5 and O6). The originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.Foundations.Program HodgeLean.Foundations
open HodgeLean.Foundations.Analytic
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.QuotientDuality

/-- The complex points of a finite categorical quotient of the fibre power by the sum-zero coordinate action carry a
coherent local rational orientation and a class whose local orientation is its generator; the fundamental class of the
fibre power pushes forward to the order of the retained coordinate subgroup times that class.
Source: Bredon, Sheaf Theory, 2nd ed. (1997), Ch. V, §9 (orientation of quotients by finite groups);
G34 v1.5, §4.1, lem:schoenR. -/
theorem retained_initial_coherent_orientation
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral W.left] [IsProjective W.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) (q : g3_power Y n ⟶ W) [IsFinite q.left]
    (hsurj : Function.Surjective (Point.map q))
    (hinv : ∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v σ ≫ q = q)
    (hquot : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v σ ≫ f = f) →
      ∃! u : W ⟶ T, q ≫ u = f)
    (hdim : dim Y.left = 1) :
    ∃ (cP : Homology ℚ (TopCat.of (ComplexPoint (g3_power Y n))) (2 * n))
      (o : LocalRationalOrientation (TopCat.of (ComplexPoint W)) (2 * n))
      (c : Homology ℚ (TopCat.of (ComplexPoint W)) (2 * n)),
      (∀ (I : SmoothOfRelativeDimension n (g3_power Y n).hom) (x : ComplexPoint (g3_power Y n)),
        localOrientation (TopCat.of (ComplexPoint (g3_power Y n))) (2 * n) cP x =
          @complexLocalOrientation (g3_power Y n) n I x) ∧
      homologyMap ℚ (2 * n) (TopCat.ofHom (Point.continuousMap q)) cP =
        (Fintype.card (SupplierTower.retainedCoordinateSubgroup S Y a e ha1 hamul n) : ℚ) • c ∧
      ∀ x, localOrientation (TopCat.of (ComplexPoint W)) (2 * n) c x = o.generator x := by
  letI := spec_g3b_geometricallyIntegral Y
  letI : SmoothOfRelativeDimension 1 Y.hom := by rw [← hdim]; infer_instance
  let P := g3_power Y n
  letI : SmoothOfRelativeDimension n P.hom := by
    simpa only [Nat.mul_one] using spec_g3_smoothOfRelativeDimension_power Y 1 n
  let G := SupplierTower.retainedCoordinateSubgroup S Y a e ha1 hamul n
  let Q := orbitSpace G (TopCat.of (ComplexPoint P))
  obtain ⟨H, hH⟩ := SupplierTower.retained_coordinate_quotient_homeomorph S Y W a e ha1 hamul n q hsurj hinv hquot
  letI : SecondCountableTopology (ComplexPoint W) := f4_secondCountable W
  letI : PseudoMetrizableSpace (ComplexPoint W) := inferInstance
  letI : T2Space Q := H.isEmbedding.t2Space
  letI : PseudoMetrizableSpace Q := H.isInducing.pseudoMetrizableSpace
  have hQ := homeomorph_contractible_basis H (ComplexTopology.finiteType_basis W)
  obtain ⟨cP, oQ, cQ, hcP, hdegree, hcQ⟩ := smooth_algebraic_orbit_orientation P n G
    (fun g => g.val.asIso) (fun _ _ => rfl) hQ (Fintype.card G) Fintype.card_pos
  let fH : Q ⟶ TopCat.of (ComplexPoint W) := TopCat.ofHom ⟨H, H.continuous⟩
  obtain ⟨o, hc, _⟩ := homeomorph_pushforward_coherent_orientation Q
    (TopCat.of (ComplexPoint W)) (2 * n) oQ cQ hcQ H
  refine ⟨cP, o, homologyMap ℚ (2 * n) fH cQ, (fun _ => hcP), ?_, hc⟩
  have hqmap : orbitMap G (TopCat.of (ComplexPoint P)) ≫ fH =
      TopCat.ofHom (Point.continuousMap q) := by
    ext x
    exact congrArg Over.Hom.left (hH x)
  rw [← hqmap, homologyMap_comp, LinearMap.comp_apply, hdegree, map_smul]

/-- A target isomorphic to the finite categorical quotient of the fibre power by the sum-zero coordinate action
carries a coherent local rational orientation and a class whose local orientation is its generator.
Source: Bredon, Sheaf Theory, 2nd ed. (1997), Ch. V, §9 (orientation of quotients by finite groups);
G34 v1.5, §4.1, lem:schoenR. -/
theorem retained_isomorphic_quotient_orientation
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W₀ W : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral W₀.left] [IsProjective W₀.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) (q : g3_power Y n ⟶ W₀) [IsFinite q.left]
    (hsurj : Function.Surjective (Point.map q))
    (hinv : ∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
      ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v σ ≫ q = q)
    (hquot : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n)),
        ∑ i, v i = 0 → supplierChart_s2_action S Y a e n v σ ≫ f = f) →
      ∃! u : W₀ ⟶ T, q ≫ u = f)
    (hdim : TopologicalSpace.dim Y.left = 1) (E : W₀ ≅ W) :
    ∃ (o : LocalRationalOrientation (TopCat.of (ComplexPoint W)) (2 * n))
      (c : Homology ℚ (TopCat.of (ComplexPoint W)) (2 * n)),
      ∀ x, localOrientation (TopCat.of (ComplexPoint W)) (2 * n) c x = o.generator x := by
  obtain ⟨_, o₀, c₀, _, _, hc₀⟩ := SupplierTower.retained_initial_coherent_orientation
    S Y W₀ a e ha1 hamul n q hsurj hinv hquot hdim
  let H := Point.isoMapHomeomorph E
  obtain ⟨o, hc, _⟩ := homeomorph_pushforward_coherent_orientation
    (TopCat.of (ComplexPoint W₀)) (TopCat.of (ComplexPoint W)) (2 * n) o₀ c₀ hc₀ H
  exact ⟨o, homologyMap ℚ (2 * n) (TopCat.ofHom ⟨H, H.continuous⟩) c₀, hc⟩

section NormalizedTrace

set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedVariables false
set_option maxHeartbeats 200000
open HodgeLean.RealDefs
open scoped Manifold ContDiff OnePoint

/-- The retained initial quotient has a class with the complex smooth-chart normalization, whose orientation integral
is `1` on every relative class pairing to `1` with the local generator.
Source: Bredon, Sheaf Theory, 2nd ed. (1997), Ch. V, §9; Bott–Tu, Differential Forms in Algebraic Topology (1982),
§§5–6; G34 v1.5, §4.1, lem:schoenR. -/
theorem retained_initial_normalized_trace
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
    : ∃ (o : LocalRationalOrientation (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)))
      (c : Homology ℚ (TopCat.of (ComplexPoint W₀)) (2 * (h + 1))),
      (∀ x, localOrientation (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)) c x = o.generator x) ∧
      (∀ (x : ComplexPoint W₀)
        (E : OpenPartialHomeomorph (ComplexPoint W₀) (Fin (h + 1) → ℂ))
        (hx : x ∈ E.source),
        (∀ j, (f4_analytification W₀).IsHolFun (fun y : E.source => E y j)) →
        localOrientation (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)) c x =
          localClassOfChart (h + 1) E x hx) ∧
      ∀ (x : ComplexPoint W₀) (v : RelativeCohomology ℚ (pointComplementPair x) (2 * (h + 1))),
        relativeCohomologyEquivDualHomology ℚ (pointComplementPair x) (2 * (h + 1)) v (o.generator x) = (1 : ℚ) →
        orientationIntegral (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)) c (relativeCohomologyToAbsolute ℚ (pointComplementPair x) (2 * (h + 1)) v) = (1 : ℚ) := by
  obtain ⟨cP, o, c, hcP, hdegree, hc⟩ := SupplierTower.retained_initial_coherent_orientation
    S Y W₀ a e ha1 hamul (h + 1) q₀ hqsurj hqinv hq hdimY
  obtain ⟨o', c', hc', hchart⟩ := normalize_complex_global_orientation W₀ (h + 1) o c hc
  refine ⟨o', c', hc', hchart, ?_⟩
  intro x v hv
  apply local_trace_normalization_aux (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)) c' x v
  rw [hc' x]
  exact hv

end NormalizedTrace

end HodgeLean.Foundations.Program.SupplierTower
