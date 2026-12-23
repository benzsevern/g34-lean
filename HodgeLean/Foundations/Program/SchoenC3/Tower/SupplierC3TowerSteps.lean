module

public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerStepsProofs

/-!
# C3 tower steps at a supplier tower (part 1 of 2)

Library retype of the C3 tower steps that feed the L4b leaf `supplier_c3_numerical_of_c3`: the G32
declarations typed with `G32JointPrefix`/ `G32JointOrientedPositiveData`, restated over a supplier
tower `R : SupplierCyclicChartTower D S h` (any finite group `G`, any chart
`S : SupplierChartData G`) and its sliced final component
`C : SupplierTowerSlicedComponent S R k hdegree W eWr`. The field map is `P.T.B/b/D ↦ R.tower.B/b/D`,
`P.C ↦ C`, `R.P.k ↦ k`, `R.hselected ↦ hdegree`, `R.P.act.cyc_positive ↦ hk`. No G32 data, no
certificate constant. The G32 originals are unchanged.

This module holds the first half, in dependency order (stage, chart and restriction steps).
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Program.ResidueSelected
open AlgebraicGeometry.RamifiedNormalization.StageFour
open scoped BigOperators Manifold ContDiff

namespace HodgeLean.Foundations.Program.SchoenC3Tower

attribute [local instance] SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY
  SupplierCyclicChartTower.integralZ SupplierCyclicChartTower.smoothZ
  SupplierCyclicChartTower.projectiveZ SupplierCyclicChartTower.integralW
  SupplierCyclicChartTower.projectiveW SupplierCyclicChartTower.integralB
  SupplierCyclicChartTower.smoothB SupplierCyclicChartTower.projectiveB
  SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC
  SupplierCyclicChartTower.finiteQ SupplierCyclicChartTower.finiteGamma
  SupplierCyclicChartTower.finiteBeta SupplierCyclicChartTower.finiteP
attribute [local instance] SupplierPairedNormalization.inst20
  SupplierPairedNormalization.inst21 SupplierPairedNormalization.inst22
  SupplierPairedNormalization.inst23 SupplierPairedNormalization.inst24
attribute [local instance] SupplierTowerSlicedComponent.hQ
attribute [local instance] SupplierTowerSlicedComponent.slice_immersion
  SupplierTowerSlicedComponent.sliceImmersion
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Both unprocessed branches cut the actual retained reduced residue
hyperplane, as ideal sheaves, at every step of the selected tower.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.4 and
Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_unprocessed_restrictions` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_unprocessed_restrictions
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin (R.r + 1)) (j : Fin R.r) (hij : i.val ≤ j.val) :
    (R.tower.D i ⟨2 * j.val, by omega⟩).comap (C.slices i).left =
        s2e_s2b_residueIdeal k (C.residue.indices j) ∧
    (R.tower.D i ⟨2 * j.val + 1, by omega⟩).comap (C.slices i).left =
        s2e_s2b_residueIdeal k (C.residue.indices j) :=
  supplier_c3_selected_unprocessed_restrictions_aux R C i j hij

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open AlgebraicGeometry.RegularPairChart in
/-- At every selected residue point, both original Rees charts are available
in the full ambient, including intersections with other unprocessed pairs.
Source: Hartshorne, Algebraic Geometry, II.7.13; Schoen, Compositio
Mathematica 65 (1988), Lemma 2.5 and Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_pair_charts` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_pair_charts
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r)
    (x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))))
    (hx : x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support) :
    ∃ (U : (R.tower.B i.castSucc).left.affineOpens)
      (u v : Γ((R.tower.B i.castSucc).left, U)),
      (Point.map (C.slices i.castSucc) x).underlying ∈ U.1 ∧
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal U = Ideal.span {u} ∧
      (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = Ideal.span {v} ∧
      ∃ (V₁ V₂ : (R.tower.B i.succ).left.affineOpens)
        (h₁ : V₁.1 ≤ (R.tower.b i).left ⁻¹ᵁ U.1)
        (h₂ : V₂.1 ≤ (R.tower.b i).left ⁻¹ᵁ U.1)
        (e₁ : ring u v ≃+* Γ((R.tower.B i.succ).left, V₁))
        (e₂ : ring v u ≃+* Γ((R.tower.B i.succ).left, V₂)),
        V₁.1 ⊔ V₂.1 = (R.tower.b i).left ⁻¹ᵁ U.1 ∧
        e₁.toRingHom.comp (coeff u v) = ((R.tower.b i).left.appLE U.1 V₁.1 h₁).hom ∧
        e₂.toRingHom.comp (coeff v u) = ((R.tower.b i).left.appLE U.1 V₂.1 h₂).hom :=
  supplier_c3_route_n_pair_charts_aux R C i x hx

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open AlgebraicGeometry.RegularPairChart in
/-- The single-pair chart cover contains every scheme point of the residue
hyperplane, rather than only its complex points.
Source: Hartshorne, Algebraic Geometry, II.3.14 and II.7.13.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_scheme_pair_charts` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_scheme_pair_charts
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r)
    (x : ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ))
    (hx : x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support) :
    ∃ (U : (R.tower.B i.castSucc).left.affineOpens)
      (u v : Γ((R.tower.B i.castSucc).left, U)),
      (C.slices i.castSucc).left x ∈ U.1 ∧
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal U = Ideal.span {u} ∧
      (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = Ideal.span {v} ∧
      ∃ (V₁ V₂ : (R.tower.B i.succ).left.affineOpens)
        (h₁ : V₁.1 ≤ (R.tower.b i).left ⁻¹ᵁ U.1)
        (h₂ : V₂.1 ≤ (R.tower.b i).left ⁻¹ᵁ U.1)
        (e₁ : ring u v ≃+* Γ((R.tower.B i.succ).left, V₁))
        (e₂ : ring v u ≃+* Γ((R.tower.B i.succ).left, V₂)),
        V₁.1 ⊔ V₂.1 = (R.tower.b i).left ⁻¹ᵁ U.1 ∧
        e₁.toRingHom.comp (coeff u v) = ((R.tower.b i).left.appLE U.1 V₁.1 h₁).hom ∧
        e₂.toRingHom.comp (coeff v u) = ((R.tower.b i).left.appLE U.1 V₂.1 h₂).hom :=
  supplier_c3_route_n_scheme_pair_charts_aux R C i x hx

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open AlgebraicGeometry.RegularPairChart AlgebraicGeometry.Conormal in
/-- Every point of the retained residue hyperplane has an ambient affine
neighborhood upstairs on which the original source-to-total ideal
comparison is invertible, using the supplied single-pair charts.
Source: Hartshorne, Algebraic Geometry, II.7.13 and II.8.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_centre_comparison_neighborhood` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_centre_comparison_neighborhood
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r)
    (p : ((C.slices i.castSucc).left.ker.comap (R.tower.b i).left).subscheme ⟶
      ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ))
    (sq : IsPullback p
      ((C.slices i.castSucc).left.ker.comap (R.tower.b i).left).subschemeι
      (C.slices i.castSucc).left (R.tower.b i).left)
    (x : ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ))
    (hx : x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support) :
    ∃ V : (R.tower.B i.succ).left.affineOpens, (C.slices i.succ).left x ∈ V.1 ∧
      IsIso ((Scheme.Modules.pullback V.1.ι).map
        (idealPullbackMap (C.slices i.castSucc).left
          ((C.slices i.castSucc).left.ker.comap (R.tower.b i).left).subschemeι
          (R.tower.b i).left p sq.w)) :=
  supplier_c3_route_n_centre_comparison_neighborhood_aux R C i p sq x hx

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open AlgebraicGeometry.RegularPairChart in
/-- At every retained residue point the two original Rees charts satisfy
the total-transform intersection identity with the actual next slice.
Source: Hartshorne, Algebraic Geometry, II.7.13;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_chart_union` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_chart_union
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r)
    (x : ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ))
    (hx : x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support) :
    let σ := (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap σ
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    ∃ (U : (R.tower.B i.castSucc).left.affineOpens)
      (V₁ V₂ : (R.tower.B i.succ).left.affineOpens),
      (C.slices i.castSucc).left x ∈ U.1 ∧
      V₁.1 ⊔ V₂.1 = σ ⁻¹ᵁ U.1 ∧
      (∀ V ∈ ({V₁, V₂} : Set (R.tower.B i.succ).left.affineOpens),
        I.ideal V = (C.slices i.succ).left.ker.ideal V ⊓
          ((K.comap σ).ideal V ⊔ I.ideal V)) :=
  supplier_c3_route_n_chart_union_aux R C i x hx

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Properness of the specified residue hyperplane excludes containment of
the retained next slice in the exceptional part of its total transform.
Source: Hartshorne, Algebraic Geometry, II.2 and II.7.13.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_component_noncontainment` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_component_noncontainment
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let σ := (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap σ
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    ¬ Set.range (C.slices i.succ).left ⊆ ((K.comap σ ⊔ I).support : Set _) :=
  supplier_c3_route_n_component_noncontainment_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The exceptional ideal plus the pulled-back penultimate component cuts
exactly the retained residue hyperplane on the next slice.
Source: Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7;
Hartshorne, Algebraic Geometry, II.7.13.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_residual_restriction` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_residual_restriction
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let E := (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap (R.tower.b i).left
    (E ⊔ I).comap (C.slices i.succ).left =
      s2e_s2b_residueIdeal k (C.residue.indices i) :=
  supplier_c3_selected_residual_restriction_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual total-transform residual intersection has the specified
reduced hyperplane scheme structure and retains its original immersion.
Source: Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7;
Hartshorne, Algebraic Geometry, II.7.13.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_residue_intersection` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_residue_intersection
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    letI := C.sliceImmersion i.succ
    let E := (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap (R.tower.b i).left
    let H := s2e_s2b_residueIdeal k (C.residue.indices i)
    ∃ e : (residualIntersection (C.slices i.succ) (E ⊔ I)).left ≅ H.subscheme,
      e.hom ≫ H.subschemeι =
        (residualIntersectionFirst (C.slices i.succ) (E ⊔ I)).left :=
  supplier_c3_route_n_residue_intersection_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original immersion of the actual residual intersection transports
its structure module to the specified untwisted hyperplane quotient.
The specified residue index and the unit structure module are retained.
Source: Hartshorne, Algebraic Geometry, II.5 and II.7.13.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_intersection_structure` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_intersection_structure
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    letI := C.sliceImmersion i.succ
    let E := (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap (R.tower.b i).left
    let Z := residualIntersection (C.slices i.succ) (E ⊔ I)
    Nonempty ((Scheme.Modules.pullback
      (s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))).hom).obj
      ((Scheme.Modules.pushforward (residualIntersectionFirst
        (C.slices i.succ) (E ⊔ I)).left).obj
          (SheafOfModules.unit Z.left.ringCatSheaf)) ≅
      pairedC3HyperplaneQuotient k (C.residue.indices i)) :=
  supplier_c3_route_n_intersection_structure_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open AlgebraicGeometry.RegularPairChart in
/-- The full actual residual subscheme at every retained step has a
normalized two-chart cover over all scheme points of its residue base.
The original ratios, coefficient maps and variable unit are retained.
Source: Hartshorne, Algebraic Geometry, II.3, II.6 and II.7.13;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_normalized_residual_cover` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_normalized_residual_cover
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let D := K ⊔ (C.slices i.castSucc).left.ker
    let ι := {x : ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ) //
      x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support}
    ∃ (U : ι → (R.tower.B i.castSucc).left.affineOpens)
      (V : ι → Fin 2 → (R.tower.B i.succ).left.affineOpens),
      (∀ x, (C.slices i.castSucc).left x.val ∈ (U x).1) ∧
      (∀ x, (V x 0).1 ⊔ (V x 1).1 = (R.tower.b i).left ⁻¹ᵁ (U x).1) ∧
      (∀ x, ∃ (u v α : Γ((R.tower.B i.castSucc).left, U x))
        (h₀ : (V x 0).1 ≤ (R.tower.b i).left ⁻¹ᵁ (U x).1)
        (h₁ : (V x 1).1 ≤ (R.tower.b i).left ⁻¹ᵁ (U x).1)
        (s : Γ((R.tower.B i.succ).left, V x 0))
        (t : Γ((R.tower.B i.succ).left, V x 1)),
        (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal (U x) = Ideal.span {u} ∧
        (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal (U x) = Ideal.span {v} ∧
        ((C.slices i.castSucc).left.app (U x).1).hom (v - α * u) = 0 ∧
        IsUnit (((C.slices i.castSucc).left.app (U x).1).hom α) ∧
        IsUnit (Ideal.Quotient.mk (D.ideal (U x)) α) ∧
        let f₀ : Γ((R.tower.B i.castSucc).left, U x) →+*
          Γ((R.tower.B i.succ).left, V x 0) := ((R.tower.b i).left.appLE (U x).1 (V x 0).1 h₀).hom
        let f₁ : Γ((R.tower.B i.castSucc).left, U x) →+*
          Γ((R.tower.B i.succ).left, V x 1) := ((R.tower.b i).left.appLE (U x).1 (V x 1).1 h₁).hom
        f₀ u = s * f₀ v ∧ f₁ v = t * f₁ u ∧
        Function.Surjective (Polynomial.eval₂RingHom f₀ s) ∧
        RingHom.ker (Polynomial.eval₂RingHom f₀ s) =
          Ideal.span {Polynomial.C u - (Polynomial.X : Polynomial Γ((R.tower.B i.castSucc).left, U x)) * Polynomial.C v} ∧
        Function.Surjective (Polynomial.eval₂RingHom f₁ t) ∧
        RingHom.ker (Polynomial.eval₂RingHom f₁ t) =
          Ideal.span {Polynomial.C v - (Polynomial.X : Polynomial Γ((R.tower.B i.castSucc).left, U x)) * Polynomial.C u}) ∧
      (⨆ j : ι × Fin 2, (D.comap (R.tower.b i).left).subschemeι ⁻¹ᵁ (V j.1 j.2).1) = ⊤ :=
  supplier_c3_route_n_normalized_residual_cover_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual residual base at any retained step is smooth, using the
original reduced residue-hyperplane restriction.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(iv,vi);
Hartshorne, Algebraic Geometry, II.8.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3_route_n_residual_base_smooth` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplierC3_route_n_residual_base_smooth
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    Smooth ((K ⊔ (C.slices i.castSucc).left.ker).subschemeι ≫
      (R.tower.B i.castSucc).hom) :=
  supplierC3_route_n_residual_base_smooth_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Each actual stage conormal has local rank-k frames on polynomial Proj.
This uses smoothness in the full retained ambient and no Route N step.
Source: Hartshorne, Algebraic Geometry, II.8, Theorem 8.17.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_stage_conormal_frames` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_stage_conormal_frames
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin (R.r + 1)) (x : pairedC3Proj k) :
    ∃ U : (pairedC3Proj k).Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj (supplierC3StageConormal C i) ≅
        (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin k) : U.toScheme.Modules)) :=
  supplier_c3_stage_conormal_frames_aux R C i x

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual stage conormal is locally free, independently of the open single-pair exact-sequence construction.
Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.4-2.5 (citation not checked against the text). Retype of
`HodgeLean.Foundations.Program.G32Native.paired_c3_stage_conormal_locallyFree` over a supplier tower (G32 record fields
replaced by the tower and sliced component). -/
theorem supplier_c3_stage_conormal_locallyFree
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin (R.r + 1)) : (supplierC3StageConormal C i).IsLocallyFree :=
  supplier_c3_stage_conormal_locallyFree_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Quasicoherence of the actual stage conormal follows from its frames. Source: Schoen, Compositio Math. 65 (1988),
Lemmas 2.4-2.5 (citation not checked against the text). Retype of
`HodgeLean.Foundations.Program.G32Native.paired_c3_stage_conormal_quasicoherent` over a supplier tower (G32 record
fields replaced by the tower and sliced component). -/
theorem supplier_c3_stage_conormal_quasicoherent
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin (R.r + 1)) : (supplierC3StageConormal C i).IsQuasicoherent :=
  supplier_c3_stage_conormal_quasicoherent_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The categorical sequence uses the original comparison as its first arrow. The geometric inputs are precisely its
injectivity and its actual cokernel. Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.4-2.5 (citation not checked
against the text). Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_step_of_cokernel` over a
supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_step_of_cokernel
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) [Mono (supplierC3StageComparison C i)]
    (e : cokernel (supplierC3StageComparison C i) ≅
      pairedC3HyperplaneQuotient k (C.residue.indices i)) :
    ∃ E : ShortComplex (pairedC3Proj k).Modules,
      E.ShortExact ∧ E.X₂.IsQuasicoherent ∧
      (∀ x : pairedC3Proj k, ∃ U : (pairedC3Proj k).Opens, x ∈ U ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj E.X₂ ≅
          (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin k) :
            U.toScheme.Modules))) ∧
      ∃ (e₁ : E.X₁ ≅ supplierC3StageConormal C i.castSucc)
        (e₂ : E.X₂ ≅ supplierC3StageConormal C i.succ),
        E.f ≫ e₂.hom = e₁.hom ≫ supplierC3StageComparison C i ∧
        Nonempty (E.X₃ ≅ pairedC3HyperplaneQuotient k (C.residue.indices i)) :=
  supplier_c3_route_n_step_of_cokernel_aux R C i e

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The supplied selected blowup is an actual isomorphism off its paired
centre, by the image-ideal universal property.
Source: Hartshorne, Algebraic Geometry, II.7.14.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_off_centre_iso` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_off_centre_iso
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let U : (R.tower.B i.castSucc).left.Opens :=
      ⟨(K.support : Set _)ᶜ, K.support.isClosed.isOpen_compl⟩
    ∃ e : ((R.tower.b i).left ⁻¹ᵁ U).toScheme ≅ U.toScheme,
      e.hom = (R.tower.b i).left ∣_ U ∧
      e.inv ≫ ((R.tower.b i).left ⁻¹ᵁ U).ι ≫ (R.tower.b i).left = U.ι :=
  supplier_c3_selected_off_centre_iso_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The supplied next slice factors through the literal total-transform
subscheme. Its projection to the old slice is the identity, and the
source-to-total square is cartesian.
Source: Hartshorne, Algebraic Geometry, II.3 and II.7.13.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_total_square` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_total_square
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let σ := (R.tower.b i).left
    let i₀ := (C.slices i.castSucc).left
    let i₁ := (C.slices i.succ).left
    let I := i₀.ker.comap σ
    ∃ (p : I.subscheme ⟶ (ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)))
      (a : (ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)) ⟶ I.subscheme),
      IsPullback p I.subschemeι i₀ σ ∧ a ≫ I.subschemeι = i₁ ∧ a ≫ p = 𝟙 _ :=
  supplier_c3_route_n_total_square_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open AlgebraicGeometry.Conormal in
/-- The source-to-total natural ideal comparison is invertible along the
actual retained next slice.
Source: Hartshorne, Algebraic Geometry, II.7.13 and II.8;
Fulton, Intersection Theory, Appendix B.6.
The two original Rees charts handle the residue hyperplane; the
off-centre isomorphism handles its complement.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_total_ideal_comparison_aux` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_total_ideal_comparison
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let σ := (R.tower.b i).left
    let i₀ := (C.slices i.castSucc).left
    let i₁ := (C.slices i.succ).left
    let I := i₀.ker.comap σ
    ∃ (p : I.subscheme ⟶ ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ))
      (sq : IsPullback p I.subschemeι i₀ σ),
      IsIso ((Scheme.Modules.pullback i₁).map
        (idealPullbackMap i₀ I.subschemeι σ p sq.w)) :=
  supplier_c3_route_n_total_ideal_comparison_aux R C i

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every point over the centre-slice intersection has an actual affine
neighborhood on which the required total-transform ideal identity holds.
Source: Hartshorne, Algebraic Geometry, II.7.13;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_union_neighborhood` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_union_neighborhood
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r)
    (y : (R.tower.B i.succ).left)
    (hslice : (R.tower.b i).left y ∈ (C.slices i.castSucc).left.ker.support)
    (hcentre : (R.tower.b i).left y ∈
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).support) :
    let σ := (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap σ
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    ∃ V : (R.tower.B i.succ).left.affineOpens, y ∈ V.1 ∧
      I.ideal V = (C.slices i.succ).left.ker.ideal V ⊓
        ((K.comap σ).ideal V ⊔ I.ideal V) :=
  supplier_c3_route_n_union_neighborhood_aux R C i y hslice hcentre

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual kernel image of each retained slice is smooth of dimension k.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.4;
Hartshorne, Algebraic Geometry, II.5 and III.10.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_slice_image_dimension` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_slice_image_dimension
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin (R.r + 1)) :
    SmoothOfRelativeDimension k
      ((C.slices i).left.ker.subschemeι ≫ (R.tower.B i).hom) :=
  supplier_c3_selected_slice_image_dimension_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The penultimate centre-slice intersection has dimension k minus one,
using the retained reduced hyperplane as a scheme.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.4;
Hartshorne, Algebraic Geometry, II.3 and III.10.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_centre_slice_dimension` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_centre_slice_dimension
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    SmoothOfRelativeDimension (k - 1)
      (((C.slices i.castSucc).left.ker ⊔ K).subschemeι ≫ (R.tower.B i.castSucc).hom) :=
  supplier_c3_selected_centre_slice_dimension_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- At every unprocessed pair, the retained residue equality supplies an
adapted equation in the actual kernel of the slice section map.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.4;
Hartshorne, Algebraic Geometry, II.3 and II.7.13.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_adapted_equation` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_adapted_equation
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin (R.r + 1)) (j : Fin R.r) (hij : i.val ≤ j.val)
    (U : (R.tower.B i).left.affineOpens) (u v : Γ((R.tower.B i).left, U))
    (hu : (R.tower.D i ⟨2 * j.val, by omega⟩).ideal U = Ideal.span {u})
    (hv : (R.tower.D i ⟨2 * j.val + 1, by omega⟩).ideal U = Ideal.span {v}) :
    ∃ a : Γ((R.tower.B i).left, U),
      ((C.slices i).left.app U.1).hom (u - a * v) = 0 :=
  supplier_c3_selected_adapted_equation_aux R C i j hij U u v hu hv

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The adapted branch equation belongs to the actual ideal sheaf of the
retained slice on the chosen ambient affine open.
Source: Hartshorne, Algebraic Geometry, II.3 and II.5.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_adapted_ideal` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_adapted_ideal
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin (R.r + 1)) (j : Fin R.r) (hij : i.val ≤ j.val)
    (U : (R.tower.B i).left.affineOpens) (u v : Γ((R.tower.B i).left, U))
    (hu : (R.tower.D i ⟨2 * j.val, by omega⟩).ideal U = Ideal.span {u})
    (hv : (R.tower.D i ⟨2 * j.val + 1, by omega⟩).ideal U = Ideal.span {v}) :
    ∃ a : Γ((R.tower.B i).left, U),
      u - a * v ∈ (C.slices i).left.ker.ideal U :=
  supplier_c3_selected_adapted_ideal_aux R C i j hij U u v hu hv

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The selected last pair retains its original simultaneous affine
étale branch coordinates at each complex residue point.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.2 and Sublemma 2.7;
Hartshorne, Algebraic Geometry, II.8.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_last_branch_coordinates` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_last_branch_coordinates
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r)
    (x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))))
    (hx : x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support) :
    ∃ (U : (R.tower.B i.castSucc).left.affineOpens) (hn : 2 ≤ h + 1)
      (z : Fin (h + 1) → Γ((R.tower.B i.castSucc).left, U)),
      (Point.map (C.slices i.castSucc) x).underlying ∈ U.1 ∧
      (MvPolynomial.eval₂Hom ((R.tower.B i.castSucc).hom.appLE ⊤ U.1 le_top).hom z).Etale ∧
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal U =
        Ideal.span {z ⟨0, by omega⟩} ∧
      (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U =
        Ideal.span {z ⟨1, by omega⟩} :=
  supplier_c3_selected_last_branch_coordinates_aux R C i hi x hx

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open IsLocalRing in
/-- At a retained residue point the original branch sections have independent
cotangent germs, and their adapted difference lies in the actual slice ideal.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.2 and Sublemma 2.7;
Hartshorne, Algebraic Geometry, II.5 and II.8.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_last_independent_germs` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_last_independent_germs
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r)
    (x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))))
    (hx : x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support) :
    let p := (C.slices i.castSucc).left x.underlying
    let A := (R.tower.B i.castSucc).left.presheaf.stalk p
    ∃ (U : (R.tower.B i.castSucc).left.affineOpens)
      (u v a : Γ((R.tower.B i.castSucc).left, U)) (hpU : p ∈ U.1),
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal U = Ideal.span {u} ∧
      (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = Ideal.span {v} ∧
      u - a * v ∈ (C.slices i.castSucc).left.ker.ideal U ∧
      ∃ (hmu : ((R.tower.B i.castSucc).left.presheaf.germ U.1 p hpU).hom u ∈ maximalIdeal A)
        (hmv : ((R.tower.B i.castSucc).left.presheaf.germ U.1 p hpU).hom v ∈ maximalIdeal A),
      LinearIndependent (ResidueField A)
        ![(maximalIdeal A).toCotangent ⟨((R.tower.B i.castSucc).left.presheaf.germ U.1 p hpU).hom u, hmu⟩,
          (maximalIdeal A).toCotangent ⟨((R.tower.B i.castSucc).left.presheaf.germ U.1 p hpU).hom v, hmv⟩] :=
  supplier_c3_selected_last_independent_germs_aux R C i hi x hx

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every actual retained ambient stage is smooth of relative dimension 2k.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.2;
Hartshorne, Algebraic Geometry, III.10.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_ambient_relative_dimension` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_ambient_relative_dimension
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin (R.r + 1)) :
    SmoothOfRelativeDimension (2 * k) (R.tower.B i).hom :=
  supplier_c3_selected_ambient_relative_dimension_aux R C i

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open IsLocalRing in
/-- Pointwise adapted generators give actual affine étale equations for the
selected slice, retaining both original branch ideals on the smaller open.
Source: Hartshorne, Algebraic Geometry, II.5 and II.8; EGA IV, 17.11.1;
Atiyah–Macdonald, Introduction to Commutative Algebra, Proposition 2.8.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_last_adapted_coordinates` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_last_adapted_coordinates
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r)
    (x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))))
    (hx : x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support) :
    ∃ (d n : ℕ) (_ : n + 1 = k) (U : (R.tower.B i.castSucc).left.affineOpens)
      (u v a : Γ((R.tower.B i.castSucc).left, U)),
      (C.slices i.castSucc).left x.underlying ∈ U.1 ∧
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal U = Ideal.span {u} ∧
      (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = Ideal.span {v} ∧
      letI := HodgeLean.Foundations.Program.s2e_step1_sectionAlgebra (R.tower.B i.castSucc) U.1
      ∃ (F : MvPolynomial (Fin d) ℂ →ₐ[ℂ] Γ((R.tower.B i.castSucc).left, U.1))
        (e : Fin (n + 2) ↪ Fin d),
        F.toRingHom.Etale ∧
        (C.slices i.castSucc).left.ker.ideal U = Ideal.span
          (Set.range (fun j : Fin (n + 1) => F (MvPolynomial.X (e j.succ)))) ∧
        v = F (MvPolynomial.X (e 0)) ∧
        u - a * v = F (MvPolynomial.X (e (0 : Fin (n + 1)).succ)) :=
  supplier_c3_selected_last_adapted_coordinates_aux R C i hi x hx

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- At the last pair, avoidance of every other branch follows from the
retained slice avoidance. The supplied Rees charts keep the original
coefficient maps and their exact polynomial kernels.
Source: Hartshorne, Algebraic Geometry, II.7.13;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_last_rees_charts` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_last_rees_charts
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r)
    (x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))))
    (hx : x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support) :
    ∃ (U : (R.tower.B i.castSucc).left.affineOpens)
      (u v : Γ((R.tower.B i.castSucc).left, U)),
      (Point.map (C.slices i.castSucc) x).underlying ∈ U.1 ∧
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal U = Ideal.span {u} ∧
      (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = Ideal.span {v} ∧
      ∃ (V₁ V₂ : (R.tower.B i.succ).left.affineOpens)
        (h₁ : V₁.1 ≤ (R.tower.b i).left ⁻¹ᵁ U.1)
        (h₂ : V₂.1 ≤ (R.tower.b i).left ⁻¹ᵁ U.1)
        (s : Γ((R.tower.B i.succ).left, V₁)) (t : Γ((R.tower.B i.succ).left, V₂)),
        V₁.1 ⊔ V₂.1 = (R.tower.b i).left ⁻¹ᵁ U.1 ∧
        let f₁ := ((R.tower.b i).left.appLE U.1 V₁.1 h₁).hom
        let f₂ := ((R.tower.b i).left.appLE U.1 V₂.1 h₂).hom
        f₁ u = s * f₁ v ∧ f₂ v = t * f₂ u ∧
        Function.Surjective (Polynomial.eval₂RingHom f₁ s) ∧
        RingHom.ker (Polynomial.eval₂RingHom f₁ s) =
          Ideal.span {Polynomial.C u - Polynomial.X * Polynomial.C v} ∧
        Function.Surjective (Polynomial.eval₂RingHom f₂ t) ∧
        RingHom.ker (Polynomial.eval₂RingHom f₂ t) =
          Ideal.span {Polynomial.C v - Polynomial.X * Polynomial.C u} :=
  supplier_c3_selected_last_rees_charts_aux R C i hi x hx

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- At every retained residue point the two original Rees charts satisfy
the total-transform intersection identity with the actual next slice.
Source: Hartshorne, Algebraic Geometry, II.7.13;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_chart_union` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_chart_union
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r)
    (x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))))
    (hx : x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support) :
    let σ := (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap σ
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    ∃ (U : (R.tower.B i.castSucc).left.affineOpens)
      (V₁ V₂ : (R.tower.B i.succ).left.affineOpens),
      (Point.map (C.slices i.castSucc) x).underlying ∈ U.1 ∧
      V₁.1 ⊔ V₂.1 = σ ⁻¹ᵁ U.1 ∧
      (∀ V ∈ ({V₁, V₂} : Set (R.tower.B i.succ).left.affineOpens),
        I.ideal V = (C.slices i.succ).left.ker.ideal V ⊓
          ((K.comap σ).ideal V ⊔ I.ideal V)) :=
  supplier_c3_selected_chart_union_aux R C i hi x hx

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The selected chart union identities hold around every scheme point
of the retained residue hyperplane, using Jacobson coverage.
Source: Hartshorne, Algebraic Geometry, II.3 and II.7.13.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_chart_union_at_point` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_chart_union_at_point
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r)
    (x : ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ))
    (hx : x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support) :
    let σ := (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap σ
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    ∃ (U : (R.tower.B i.castSucc).left.affineOpens)
      (V₁ V₂ : (R.tower.B i.succ).left.affineOpens),
      (C.slices i.castSucc).left x ∈ U.1 ∧
      V₁.1 ⊔ V₂.1 = σ ⁻¹ᵁ U.1 ∧
      (∀ V ∈ ({V₁, V₂} : Set (R.tower.B i.succ).left.affineOpens),
        I.ideal V = (C.slices i.succ).left.ker.ideal V ⊓
          ((K.comap σ).ideal V ⊔ I.ideal V)) :=
  supplier_c3_selected_chart_union_at_point_aux R C i hi x hx

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On an actual selected Rees chart, the next slice cuts the residual component at the translated raw ratio. The slice
ideal is the stored one. Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.4-2.5 (citation not checked against the
text). Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3_selected_chart_marked_ideal` over a supplier
tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplierC3_selected_chart_marked_ideal
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (U : (R.tower.B i.castSucc).left.affineOpens)
    [Nonempty ((C.slices i.castSucc).left ⁻¹ᵁ U.1)]
    (V : (R.tower.B i.succ).left.affineOpens)
    (hV : V.1 ≤ (R.tower.b i).left ⁻¹ᵁ U.1)
    (u v α : Γ((R.tower.B i.castSucc).left, U))
    (t : Γ((R.tower.B i.succ).left, V))
    (hu : (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal U = Ideal.span {u})
    (hv : (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = Ideal.span {v})
    (hrel : ((R.tower.b i).left.appLE U.1 V.1 hV).hom v =
      t * ((R.tower.b i).left.appLE U.1 V.1 hV).hom u)
    (hs : Function.Surjective
      (Polynomial.eval₂RingHom ((R.tower.b i).left.appLE U.1 V.1 hV).hom t))
    (hk : RingHom.ker
      (Polynomial.eval₂RingHom ((R.tower.b i).left.appLE U.1 V.1 hV).hom t) =
      Ideal.span {Polynomial.C v - Polynomial.X * Polynomial.C u})
    (hα : ((C.slices i.castSucc).left.app U.1).hom (v - α * u) = 0) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let M := (K ⊔ (C.slices i.castSucc).left.ker).comap (R.tower.b i).left
    let q := Ideal.Quotient.mk (M.ideal V)
    Ideal.map q ((C.slices i.succ).left.ker.ideal V) =
      Ideal.span {q t - q (((R.tower.b i).left.appLE U.1 V.1 hV).hom α)} :=
  supplierC3_selected_chart_marked_ideal_aux R C i U V hV u v α t hu hv hrel hs hk hα

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The two original branch equations in any selected affine neighbourhood
have a variable normalization coefficient invertible on the actual slice.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.4;
Hartshorne, Algebraic Geometry, II.3 and II.6.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3_selected_affine_normalization_unit` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplierC3_selected_affine_normalization_unit
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (U : (R.tower.B i.castSucc).left.affineOpens)
    [Nonempty ((C.slices i.castSucc).left ⁻¹ᵁ U.1)]
    (u v : Γ((R.tower.B i.castSucc).left, U))
    (hu : (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal U = Ideal.span {u})
    (hv : (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = Ideal.span {v}) :
    ∃ α : Γ((R.tower.B i.castSucc).left, U),
      ((C.slices i.castSucc).left.app U.1).hom (v - α * u) = 0 ∧
        IsUnit (((C.slices i.castSucc).left.app U.1).hom α) ∧
        IsUnit (Ideal.Quotient.mk
          (((R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
            R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩) ⊔
            (C.slices i.castSucc).left.ker).ideal U) α) :=
  supplierC3_selected_affine_normalization_unit_aux R C i U u v hu hv

end HodgeLean.Foundations.Program.SchoenC3Tower
