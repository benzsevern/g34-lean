module

public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerProofs
public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerSteps

/-!
# C3 tower steps at a supplier tower (part 2 of 2)

Library retype of the C3 tower steps that feed the L4b leaf `supplier_c3_numerical_of_c3`: the G32
declarations typed with `G32JointPrefix`/ `G32JointOrientedPositiveData`, restated over a supplier
tower `R : SupplierCyclicChartTower D S h` (any finite group `G`, any chart
`S : SupplierChartData G`) and its sliced final component
`C : SupplierTowerSlicedComponent S R k hdegree W eWr`. The field map is `P.T.B/b/D ↦ R.tower.B/b/D`,
`P.C ↦ C`, `R.P.k ↦ k`, `R.hselected ↦ hdegree`, `R.P.act.cyc_positive ↦ hk`. No G32 data, no
certificate constant. The G32 originals are unchanged.

This module holds the second half, in dependency order (Route N, frame and numerical steps).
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
/-- The actual last selected Rees charts cover the entire residual subscheme,
including the points not represented by complex points.
Source: Hartshorne, Algebraic Geometry, II.3 and II.7.13.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3_selected_residual_open_cover` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplierC3_selected_residual_open_cover
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let D := K ⊔ (C.slices i.castSucc).left.ker
    let ι := {x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))) //
      x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support}
    ∃ (U : ι → (R.tower.B i.castSucc).left.affineOpens)
      (V : ι → Fin 2 → (R.tower.B i.succ).left.affineOpens),
      (∀ x, (Point.map (C.slices i.castSucc) x.val).underlying ∈ (U x).1) ∧
      (∀ x, (V x 0).1 ⊔ (V x 1).1 = (R.tower.b i).left ⁻¹ᵁ (U x).1) ∧
      (∀ x, ∃ (u v : Γ((R.tower.B i.castSucc).left, U x))
        (h₀ : (V x 0).1 ≤ (R.tower.b i).left ⁻¹ᵁ (U x).1)
        (h₁ : (V x 1).1 ≤ (R.tower.b i).left ⁻¹ᵁ (U x).1)
        (s : Γ((R.tower.B i.succ).left, V x 0))
        (t : Γ((R.tower.B i.succ).left, V x 1)),
        (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal (U x) = Ideal.span {u} ∧
        (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal (U x) = Ideal.span {v} ∧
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
  supplierC3_selected_residual_open_cover_aux R C i hi

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The entire selected residual component has a Rees cover carrying the
variable normalization coefficient and its unit value on the residual base.
Source: Hartshorne, Algebraic Geometry, II.3 and II.7.13.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3_selected_normalized_residual_open_cover` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplierC3_selected_normalized_residual_open_cover
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let D := K ⊔ (C.slices i.castSucc).left.ker
    let ι := {x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))) //
      x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support}
    ∃ (U : ι → (R.tower.B i.castSucc).left.affineOpens)
      (V : ι → Fin 2 → (R.tower.B i.succ).left.affineOpens),
      (∀ x, (Point.map (C.slices i.castSucc) x.val).underlying ∈ (U x).1) ∧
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
  supplierC3_selected_normalized_residual_open_cover_aux R C i hi

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The C3 ideal on the selected tower cuts precisely the stored residue
hyperplane at its own pair, with the existing slice coordinates retained.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(iv,vi),
proof of Lemma 2.4, and Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3_selected_residual_restriction` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplierC3_selected_residual_restriction
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} (W : Over (Spec ↧ℂ))
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let σ := (R.tower.b i).left
    let i₀ := (C.slices i.castSucc).left
    (K.comap σ ⊔ i₀.ker.comap σ).comap (C.slices i.succ).left =
      s2e_s2b_residueIdeal k (C.residue.indices i) :=
  supplierC3_selected_residual_restriction_aux R W eWr C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The paired centre cuts the retained hyperplane already on the penultimate
slice, before taking its inverse image in the last blow-up.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(iv,vi).
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3_selected_penultimate_restriction` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplierC3_selected_penultimate_restriction
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} (W : Over (Spec ↧ℂ))
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    K.comap (C.slices i.castSucc).left =
      s2e_s2b_residueIdeal k (C.residue.indices i) :=
  supplierC3_selected_penultimate_restriction_aux R W eWr C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual base D of the residual component is smooth over the ground
field, using the retained hyperplane rather than a dimension count.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(iv,vi);
Hartshorne, Algebraic Geometry, II.8.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3_selected_residual_base_smooth` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplierC3_selected_residual_base_smooth
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} (W : Over (Spec ↧ℂ))
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    Smooth ((K ⊔ (C.slices i.castSucc).left.ker).subschemeι ≫
      (R.tower.B i.castSucc).hom) :=
  supplierC3_selected_residual_base_smooth_aux R W eWr C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The selected blow-up step is dominant and quasi-compact. Dominance
comes from the retained dominant generic source, and quasi-compactness
from the projective structure morphisms.
Source: Hartshorne, Algebraic Geometry, II.7.13.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3_selected_ruling_step_properties` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplierC3_selected_ruling_step_properties
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) : IsDominant (R.tower.b i).left ∧ QuasiCompact (R.tower.b i).left :=
  supplierC3_selected_ruling_step_properties_aux R C i

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every point over the centre-slice intersection has an actual affine
neighborhood on which the required total-transform ideal identity holds.
Source: Hartshorne, Algebraic Geometry, II.7.13;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_residual_union_neighborhood` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_residual_union_neighborhood
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r)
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
  supplier_c3_selected_residual_union_neighborhood_aux R C i hi y hslice hcentre

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Transport the full-system factorization to the supplied stage-zero
ambient scheme and to the polynomial projective slice.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(ii).
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_initial_fibre_geometry` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_initial_fibre_geometry
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (hr : 0 < R.r) :
    Nonempty (SupplierC3InitialFibreGeometry R C) :=
  supplier_c3_initial_fibre_geometry_aux R C hr

/-- Normalize the actual inclusion by changing coordinates on its full
fibre. The source parameterization is retained literally. The ambient
isomorphism is a scheme isomorphism, since the flag's maps are not stated
over the coefficient spectrum.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(ii);
Hartshorne, Algebraic Geometry, II.7.1, projective linear coordinates.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_initial_flag_coordinate_normalization_aux` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_initial_flag_coordinate_normalization
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (hr : 0 < R.r)
    (F : SupplierC3InitialFlag R C) :
    ∃ e : ProjectiveSpace (Fin (k + R.r)) (Spec ↧ℂ) ≅
        ProjectiveSpace (Fin (k + R.r)) (Spec ↧ℂ),
      F.inclusion ≫ e.hom = pairedC3InitialCoordinateInclusion k R.r hr :=
  supplier_c3_initial_flag_coordinate_normalization_aux R C hr F

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- B0.1, with B0.2 transported from the full initial Abel fibre frame.
The sequence is short exact, including injectivity at its left end.
Source: Hartshorne, Algebraic Geometry, II.8.12;
ACGH, Geometry of Algebraic Curves I, IV.1–IV.3;
`paired_c3_full_abel_fibre_conormal` for the genus-rank first term.
Checked: assembly from the retained full fibre and the natural smooth
conormal flag, with the original slice source retained.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_initial_flag_exact_aux` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_initial_flag_exact
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (hr : 0 < R.r) :
    Nonempty (SupplierC3InitialFlag R C) :=
  supplier_c3_initial_flag_exact_aux R C hr

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- B0.3: the actual inclusion in the full fibre has the negative linear
conormal, with one summand for each independent pair-residue sum.
Source: Hartshorne, Algebraic Geometry, II.8.12;
Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(ii).
Checked: transport from the coordinate inclusion and normalization statements.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_initial_flag_linear_conormal_aux` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_initial_flag_linear_conormal
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (hr : 0 < R.r)
    (F : SupplierC3InitialFlag R C) :
    Nonempty (s2c_conormal F.inclusion ≅ pairedC3SplitBundle k 0 (R.r - 1)) :=
  supplier_c3_initial_flag_linear_conormal_aux R C hr F

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The selected initial linear subspace has the split conormal of its
flag in the full initial Abel fibre. Only this stage uses an Abel fibre.
Source: Hartshorne, Algebraic Geometry, II.8.12 and III.5.1;
ACGH, Geometry of Algebraic Curves I, IV.1–IV.3;
Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(ii).
Checked: assembly from the geometric flag, linear conormal and positive-twist section.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_initial_aux` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_initial
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (hr : 0 < R.r) :
    Nonempty (supplierC3StageConormal C 0 ≅
      pairedC3SplitBundle k (k + 1 - R.r) (R.r - 1)) :=
  supplier_c3_route_n_initial_aux R C hr

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual residual-intersection conormal is the untwisted structure
module on that same intersection scheme.
Source: Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7, pp. 16–17;
Hartshorne, Algebraic Geometry, II.7.13 and II.8;
Fulton, Intersection Theory, Appendix B.6.
The normalized paired-ratio maps glue to a smooth marked ruling at every
retained stage. Flat conormal base change identifies its actual marked
fibre conormal with the untwisted structure module.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_intersection_conormal_unit_aux` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_intersection_conormal_unit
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
    Nonempty (s2c_conormal (residualIntersectionSecond (C.slices i.succ) (E ⊔ I)).left ≅
      (SheafOfModules.unit Z.left.ringCatSheaf : Z.left.Modules)) :=
  supplier_c3_route_n_intersection_conormal_unit_aux R C i

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every selected paired blowup has the scheme-theoretic total transform
union with its actual reduced next slice. No adapted slice generators
are required for this ideal identity.
Source: Hartshorne, Algebraic Geometry, II.7.13;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_total_transform` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_total_transform
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let σ := (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap σ
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    I = (C.slices i.succ).left.ker ⊓ (K.comap σ ⊔ I) :=
  supplier_c3_route_n_total_transform_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open AlgebraicGeometry.Conormal in
/-- The actual stage comparison has the direct image of the actual
residual-intersection conormal as its cokernel. All arrows are retained;
no trivialization of that final conormal is asserted here.
Source: Fulton, Intersection Theory, Appendix B.7.4;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_residual_cokernel` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_residual_cokernel
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    letI := C.sliceImmersion i.succ
    let E := (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap (R.tower.b i).left
    Nonempty (cokernel (supplierC3StageComparison C i) ≅
      (Scheme.Modules.pullback (s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))).hom).obj
        ((Scheme.Modules.pushforward
          (residualIntersectionFirst (C.slices i.succ) (E ⊔ I)).left).obj
            (s2c_conormal (residualIntersectionSecond (C.slices i.succ) (E ⊔ I)).left))) :=
  supplier_c3_route_n_residual_cokernel_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A trivialization of the actual residual-intersection conormal gives
the specified untwisted cokernel of the actual stage comparison.
This assembly transports that trivialization; it does not supply it.
Source: Fulton, Intersection Theory, Appendix B.7.4;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_hyperplane_cokernel_of_unit` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_hyperplane_cokernel_of_unit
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
    ∀ eUnit : s2c_conormal (residualIntersectionSecond (C.slices i.succ) (E ⊔ I)).left ≅
      (SheafOfModules.unit Z.left.ringCatSheaf : Z.left.Modules),
      Nonempty (cokernel (supplierC3StageComparison C i) ≅
        pairedC3HyperplaneQuotient k (C.residue.indices i)) :=
  supplier_c3_route_n_hyperplane_cokernel_of_unit_aux R C i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual natural comparison has the specified untwisted residue
hyperplane pushforward as its categorical cokernel.
Source: Hartshorne, Algebraic Geometry, II.7.13 and II.8;
Fulton, Intersection Theory, Appendix B.6.
The normalized intersection conormal trivialization supplies the
geometric input; the natural cokernel and hyperplane transports are retained.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_hyperplane_cokernel_aux` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_hyperplane_cokernel
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 < R.r) :
    Nonempty (cokernel (supplierC3StageComparison C i) ≅
      pairedC3HyperplaneQuotient k (C.residue.indices i)) :=
  supplier_c3_route_n_hyperplane_cokernel_aux R C i hi

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open AlgebraicGeometry.Conormal in
/-- The actual total-transform union and the existing rank-k slice frames
reduce native retained-step monicity to invertibility of the natural
source-to-total ideal comparison along the next slice. The displayed
comparison is input data to this assembly.
Source: Hartshorne, Algebraic Geometry, II.7.13 and II.8.17;
Fulton, Intersection Theory, Appendix B.6.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_comparison_mono_of_total_ideal` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_comparison_mono_of_total_ideal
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
    (hcomp : IsIso ((Scheme.Modules.pullback (C.slices i.succ).left).map
      (idealPullbackMap (C.slices i.castSucc).left
        ((C.slices i.castSucc).left.ker.comap (R.tower.b i).left).subschemeι
        (R.tower.b i).left p sq.w))) :
    Mono (supplierC3StageComparison C i) :=
  supplier_c3_route_n_comparison_mono_of_total_ideal_aux R C i p sq hcomp

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The natural retained-stage comparison is monic in the full ambient.
Source: Hartshorne, Algebraic Geometry, II.7.13 and II.8.17;
Fulton, Intersection Theory, Appendix B.6.
The equal-rank union assembly uses the source-to-total ideal comparison
along the actual next slice.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_comparison_mono_aux` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_comparison_mono
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 < R.r) :
    Mono (supplierC3StageComparison C i) :=
  supplier_c3_route_n_comparison_mono_aux R C i hi

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The natural conormal comparison is an elementary modification with
untwisted quotient on the pair's own reduced hyperplane. Local frames
refer to the full ambient, including intersections with other pairs.
Source: Hartshorne, Algebraic Geometry, II.7.17.3 and II.8.17;
Fulton, Intersection Theory, Appendix B.6.
Open: the normalized residual-intersection conormal trivialization.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_step_aux` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_step
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 < R.r) :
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
  supplier_c3_route_n_step_aux R C i hi

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The strict-prefix induction excludes the last blow-up and keeps its own pair's reduced hyperplane at each preceding
step. Open: uses the three named Route N steps. Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.4-2.5 (citation not
checked against the text). Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_stage` over a supplier
tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_stage
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (n : ℕ) (hn : n < R.r) :
    Nonempty (supplierC3StageConormal C ⟨n, by omega⟩ ≅
      pairedC3SplitBundle k (k + 1 - R.r + n) (R.r - 1 - n)) :=
  supplier_c3_route_n_stage_aux R C n hn

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- At stage r−1 the negative-twist summands have all been exchanged. Open: uses the three named Route N steps through
the strict-prefix induction. Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.4-2.5 (citation not checked against
the text). Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_route_n_penultimate_frame` over a supplier tower
(G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_route_n_penultimate_frame
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (last : Fin R.r) (hlast : last.val + 1 = R.r) :
    Nonempty (supplierC3StageConormal C last.castSucc ≅
      (SheafOfModules.free (Fin k) : (pairedC3Proj k).Modules)) :=
  supplier_c3_route_n_penultimate_frame_aux R C last hlast

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The geometric conormal extension on the actual penultimate slice,
written through the polynomial projective-space identification. Construct
it from the Route N frame on the strict prefix of the full ambient tower.
The two outer frames have ranks g and r−1.
Source: ACGH, Geometry of Algebraic Curves I, IV.1–IV.3;
Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(ii) and proof of
Lemma 2.4; Hartshorne, Algebraic Geometry, II.8, Theorem 8.17.
Open: uses the initial flag, single-pair modification and projective splitting
steps in PairedC3RouteNInitial, PairedC3RouteNStep and PairedC3RouteNSplitting.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_penultimate_extension_aux` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_penultimate_extension
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (last : Fin R.r) (hlast : last.val + 1 = R.r) :
    let N := Proj (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ)
    let e := s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))
    let i₀ := (C.slices last.castSucc).left
    ∃ E : ShortComplex N.Modules,
      E.ShortExact ∧ E.X₂.IsQuasicoherent ∧
      Nonempty (E.X₂ ≅ (Scheme.Modules.pullback e.hom).obj (s2c_conormal i₀)) ∧
      Nonempty (E.X₁ ≅ SheafOfModules.free (Fin (k + 1 - R.r))) ∧
      Nonempty (E.X₃ ≅ SheafOfModules.free (Fin (R.r - 1))) :=
  supplier_c3_penultimate_extension_aux R C last hlast

/-- A witness of the retained penultimate frame.
Source: Schoen, Compositio Mathematica 65 (1988), proof of Lemma 2.4;
Hartshorne, Algebraic Geometry, III, Theorem 5.1.
Retype of `HodgeLean.Foundations.Program.G32Native.paired_c3_penultimate_frame_witness` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_penultimate_frame_witness
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (last : Fin R.r) (hlast : last.val + 1 = R.r) :
    Nonempty (s2c_conormal (C.slices last.castSucc).left ≅
      (SheafOfModules.free (R :=
        (ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)).ringCatSheaf)
        (Fin k) :
        (ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)).Modules)) :=
  supplier_c3_penultimate_frame_witness_aux R C last hlast

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual slice ideal on selected chart 1 is the normalized marked ideal. Source: Schoen, Compositio Math. 65
(1988), Lemmas 2.4-2.5 (citation not checked against the text). Retype of
`HodgeLean.Foundations.Program.ResidueSelected.pairedC3_route_n_parameter_marked_ideal_1` over a supplier tower (G32
record fields replaced by the tower and sliced component). -/
theorem supplierC3_route_n_parameter_marked_ideal_1
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (C₁ : SupplierC3RouteNRulingParameters R C i)
    (x : {x : ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ) //
      x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support}) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let D := K ⊔ (C.slices i.castSucc).left.ker
    let M := D.comap (R.tower.b i).left
    let q := Ideal.Quotient.mk (M.ideal (C₁.V x 1))
    let b := pairedC3AffineResidualCoefficient (R.tower.b i).left D (C₁.U x) (C₁.V x 1) (C₁.h₁ x)
    let β := Units.map b.toMonoidHom (C₁.equations x).2.2.2.2.1.unit
    Ideal.map q ((C.slices i.succ).left.ker.ideal (C₁.V x 1)) =
      Ideal.span {((↑β⁻¹ : Γ((R.tower.B i.succ).left, C₁.V x 1) ⧸ M.ideal (C₁.V x 1)) *
        q (C₁.t x) - 1)} :=
  supplierC3_route_n_parameter_marked_ideal_1_aux R C i C₁ x

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual slice ideal on selected chart 0 is the normalized marked ideal. Source: Schoen, Compositio Math. 65
(1988), Lemmas 2.4-2.5 (citation not checked against the text). Retype of
`HodgeLean.Foundations.Program.ResidueSelected.pairedC3_route_n_parameter_marked_ideal_0` over a supplier tower (G32
record fields replaced by the tower and sliced component). -/
theorem supplierC3_route_n_parameter_marked_ideal_0
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (C₁ : SupplierC3RouteNRulingParameters R C i)
    (x : {x : ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ) //
      x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support}) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let D := K ⊔ (C.slices i.castSucc).left.ker
    let M := D.comap (R.tower.b i).left
    let q := Ideal.Quotient.mk (M.ideal (C₁.V x 0))
    let b := pairedC3AffineResidualCoefficient (R.tower.b i).left D (C₁.U x) (C₁.V x 0) (C₁.h₀ x)
    let β := Units.map b.toMonoidHom (C₁.equations x).2.2.2.2.1.unit
    Ideal.map q ((C.slices i.succ).left.ker.ideal (C₁.V x 0)) =
      Ideal.span {((↑β : Γ((R.tower.B i.succ).left, C₁.V x 0) ⧸ M.ideal (C₁.V x 0)) *
        q (C₁.s x) - 1)} :=
  supplierC3_route_n_parameter_marked_ideal_0_aux R C i C₁ x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Around a closed point of the reduced residue divisor, restrict the
supplied Rees charts to pointwise adapted étale equations for the actual slice.
The resulting regular equations refer to the pulled-back ideal itself.
Source: Hartshorne, Algebraic Geometry, II.5, II.7.13 and II.8;
Atiyah–Macdonald, Introduction to Commutative Algebra, Proposition 2.8;
EGA IV, 17.11.1.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_centre_frame_charts_aux` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_centre_frame_charts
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
    ∃ U : (R.tower.B i.castSucc).left.Opens,
      (C.slices i.castSucc).left x.underlying ∈ U ∧
      ∀ y : (R.tower.B i.succ).left, σ y ∈ U →
        σ y ∈ (C.slices i.castSucc).left.ker.support →
        ∃ (A : CommRingCat.{0}) (j : Spec A ⟶ (R.tower.B i.succ).left)
      (_ : IsOpenImmersion j), y ∈ j.opensRange ∧
      ∃ f : Fin k → A, RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f) ∧
        Ideal.map (Scheme.ΓSpecIso A).hom.hom
          ((I.comap j).ideal ⟨⊤, isAffineOpen_top _⟩) = Ideal.span (Set.range f) :=
  supplier_c3_selected_centre_frame_charts_aux R C i hi x hx

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The centre-chart neighbourhoods cover all scheme points of the
retained residue divisor, by Jacobson coverage on the projective slice.
Source: Hartshorne, Algebraic Geometry, II.3.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_centre_frame_chart_at_point` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_centre_frame_chart_at_point
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r)
    (x : ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ))
    (hx : x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support) :
    let σ := (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap σ
    ∃ U : (R.tower.B i.castSucc).left.Opens,
      (C.slices i.castSucc).left x ∈ U ∧
      ∀ y : (R.tower.B i.succ).left, σ y ∈ U →
        σ y ∈ (C.slices i.castSucc).left.ker.support →
        ∃ (A : CommRingCat.{0}) (j : Spec A ⟶ (R.tower.B i.succ).left)
      (_ : IsOpenImmersion j), y ∈ j.opensRange ∧
      ∃ f : Fin k → A, RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f) ∧
        Ideal.map (Scheme.ΓSpecIso A).hom.hom
          ((I.comap j).ideal ⟨⊤, isAffineOpen_top _⟩) = Ideal.span (Set.range f) :=
  supplier_c3_selected_centre_frame_chart_at_point_aux R C i hi x hx

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Off the paired centre, transport smooth-slice regular equations through
the actual off-centre isomorphism, retaining the pulled-back ideal.
Source: Hartshorne, Algebraic Geometry, II.5, II.7.14 and II.8.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_off_centre_frame_chart_aux` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_off_centre_frame_chart
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r)
    (y : (R.tower.B i.succ).left)
    (hslice : (R.tower.b i).left y ∈ (C.slices i.castSucc).left.ker.support)
    (hcentre : (R.tower.b i).left y ∉
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).support) :
    let I := (C.slices i.castSucc).left.ker.comap (R.tower.b i).left
    ∃ (A : CommRingCat.{0}) (j : Spec A ⟶ (R.tower.B i.succ).left)
      (_ : IsOpenImmersion j), y ∈ j.opensRange ∧
      ∃ f : Fin k → A, RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f) ∧
        Ideal.map (Scheme.ΓSpecIso A).hom.hom
          ((I.comap j).ideal ⟨⊤, isAffineOpen_top _⟩) = Ideal.span (Set.range f) :=
  supplier_c3_selected_off_centre_frame_chart_aux R C i hi y hslice hcentre

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Select a regular affine chart at each point of the actual total
transform, and take its quotient conormal frame of rank k.
Source: Hartshorne, Algebraic Geometry, II.5, II.7.13 and II.8;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_total_transform_frames` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_total_transform_frames
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    let I := (C.slices i.castSucc).left.ker.comap (R.tower.b i).left
    ∀ x : I.subscheme, ∃ (U : I.subscheme.Opens), x ∈ U ∧ IsAffine U.toScheme ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj (s2c_conormal I.subschemeι) ≅
        (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin k) : U.toScheme.Modules)) :=
  supplier_c3_selected_total_transform_frames_aux R C i hi

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The last selected blowup has the scheme-theoretic total transform
union with its actual reduced next slice. No adapted slice generators
are required for this ideal identity.
Source: Hartshorne, Algebraic Geometry, II.7.13;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3_selected_last_total_transform` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplierC3_selected_last_total_transform
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    let σ := (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap σ
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    I = (C.slices i.succ).left.ker ⊓ (K.comap σ ⊔ I) :=
  supplierC3_selected_last_total_transform_aux R C i hi

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The selected final-stage ideal, local frames and marked ruling use one map.
Source: Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7;
Hartshorne, Algebraic Geometry, II.7.13 and II.8.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_final_geometry` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_final_geometry
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    ∃ σ : (R.tower.B (Fin.last R.r)).left ⟶ (R.tower.B i.castSucc).left,
      let I := (C.slices i.castSucc).left.ker.comap σ
      let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
      let M := K.comap σ ⊔ I
      I = C.ℓ.left.ker ⊓ M ∧
      (∀ x : I.subscheme, ∃ U : I.subscheme.Opens,
        x ∈ U ∧ IsAffine U.toScheme ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj (s2c_conormal I.subschemeι) ≅
          (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin k) :
            U.toScheme.Modules))) ∧
      (¬ Set.range C.ℓ.left ⊆ (M.support : Set _)) ∧
      M.comap C.ℓ.left =
        s2e_s2b_residueIdeal k (C.residue.indices i) ∧
      ∃ g : G32Native.residualComponent (V := R.tower.B (Fin.last R.r)) M ⟶
          AlgebraicGeometry.RamifiedNormalization.StageFour.projectiveLine,
        Smooth g.left ∧ CategoryTheory.IsPullback
          (G32Native.residualIntersection C.ℓ M).hom
          (G32Native.residualIntersectionSecond C.ℓ M).left
          (AlgebraicGeometry.RamifiedNormalization.StageFour.projectiveLineChart
            1 (1 : ℂ)).left g.left :=
  supplier_c3_selected_final_geometry_aux R C i hi

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual slice ideal on selected chart 0 is the normalized marked ideal. Source: Schoen, Compositio Math. 65
(1988), Lemmas 2.4-2.5 (citation not checked against the text). Retype of
`HodgeLean.Foundations.Program.ResidueSelected.pairedC3_selected_parameter_marked_ideal_0` over a supplier tower (G32
record fields replaced by the tower and sliced component). -/
theorem supplierC3_selected_parameter_marked_ideal_0
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (C₁ : SupplierC3SelectedRulingParameters R C i)
    (x : {x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))) //
      x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support}) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let D := K ⊔ (C.slices i.castSucc).left.ker
    let M := D.comap (R.tower.b i).left
    let q := Ideal.Quotient.mk (M.ideal (C₁.V x 0))
    let b := pairedC3AffineResidualCoefficient (R.tower.b i).left D (C₁.U x) (C₁.V x 0) (C₁.h₀ x)
    let β := Units.map b.toMonoidHom (C₁.equations x).2.2.2.2.1.unit
    Ideal.map q ((C.slices i.succ).left.ker.ideal (C₁.V x 0)) =
      Ideal.span {((↑β : Γ((R.tower.B i.succ).left, C₁.V x 0) ⧸ M.ideal (C₁.V x 0)) *
        q (C₁.s x) - 1)} :=
  supplierC3_selected_parameter_marked_ideal_0_aux R C i C₁ x

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual slice ideal on selected chart 1 is the normalized marked ideal. Source: Schoen, Compositio Math. 65
(1988), Lemmas 2.4-2.5 (citation not checked against the text). Retype of
`HodgeLean.Foundations.Program.ResidueSelected.pairedC3_selected_parameter_marked_ideal_1` over a supplier tower (G32
record fields replaced by the tower and sliced component). -/
theorem supplierC3_selected_parameter_marked_ideal_1
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (C₁ : SupplierC3SelectedRulingParameters R C i)
    (x : {x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))) //
      x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support}) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let D := K ⊔ (C.slices i.castSucc).left.ker
    let M := D.comap (R.tower.b i).left
    let q := Ideal.Quotient.mk (M.ideal (C₁.V x 1))
    let b := pairedC3AffineResidualCoefficient (R.tower.b i).left D (C₁.U x) (C₁.V x 1) (C₁.h₁ x)
    let β := Units.map b.toMonoidHom (C₁.equations x).2.2.2.2.1.unit
    Ideal.map q ((C.slices i.succ).left.ker.ideal (C₁.V x 1)) =
      Ideal.span {((↑β⁻¹ : Γ((R.tower.B i.succ).left, C₁.V x 1) ⧸ M.ideal (C₁.V x 1)) *
        q (C₁.t x) - 1)} :=
  supplierC3_selected_parameter_marked_ideal_1_aux R C i C₁ x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual residual union carries the selected frames, pullback and ruling.
Source: Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7;
Hartshorne, Algebraic Geometry, II.7.13 and II.8.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.paired_c3_selected_final_union_geometry` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_selected_final_union_geometry
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    ∃ σ : (R.tower.B (Fin.last R.r)).left ⟶ (R.tower.B i.castSucc).left,
      let I := (C.slices i.castSucc).left.ker.comap σ
      let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
      let M := K.comap σ ⊔ I
      ∃ p : (G32Native.residualUnion C.ℓ M).left ⟶
          ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ),
      ∃ sq : CategoryTheory.IsPullback p (G32Native.residualUnionι C.ℓ M).left
          (C.slices i.castSucc).left σ,
      (∀ x : (G32Native.residualUnion C.ℓ M).left,
        ∃ U : (G32Native.residualUnion C.ℓ M).left.Opens,
          x ∈ U ∧ IsAffine U.toScheme ∧
          Nonempty ((Scheme.Modules.pullback U.ι).obj
            (s2c_conormal (G32Native.residualUnionι C.ℓ M).left) ≅
            (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin k) :
              U.toScheme.Modules))) ∧
      (¬ (C.ℓ.left.ker.support : Set (R.tower.B (Fin.last R.r)).left) ⊆
        (M.support : Set (R.tower.B (Fin.last R.r)).left)) ∧
      M.comap C.ℓ.left = s2e_s2b_residueIdeal k (C.residue.indices i) ∧
      ∃ g : G32Native.residualComponent (V := R.tower.B (Fin.last R.r)) M ⟶
          AlgebraicGeometry.RamifiedNormalization.StageFour.projectiveLine,
        Smooth g.left ∧ CategoryTheory.IsPullback
          (G32Native.residualIntersection C.ℓ M).hom
          (G32Native.residualIntersectionSecond C.ℓ M).left
          (AlgebraicGeometry.RamifiedNormalization.StageFour.projectiveLineChart
            1 (1 : ℂ)).left g.left :=
  supplier_c3_selected_final_union_geometry_aux R C i hi

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A normalized residual hyperplane supplies the numerical functional on the retained slice.
The normal-field input is U1. No curve, quotient, slice or supported class is chosen here.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.6 and Sublemma 2.7;
Fulton, Intersection Theory, Corollary 6.3.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.jointSelected_numerical_of_normalized_residual` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_numerical_of_normalized_residual
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h)
    {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    [IsIntegral W.left] [IsProjective W.hom]
    (c : letI := C.hQ; s2e_supportedClass W (s2e_componentCycle C.ι ℚ) k)
    (hc : letI := C.hQ; a3b4_IsCycleClass W.hom (s2e_componentCycle C.ι ℚ) k c)
    (I : (ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)).IdealSheafData)
    (n : Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)) ≅
      Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)))
    (hI : I.comap n.hom.left = s2e_hyperplaneIdeal k)
    (F : G32Native.PairedResidualPresentation
      (Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)))
      (R.tower.B (Fin.last R.r)) C.ℓ k
      ((Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf))) :
    ∃ degree : Cohomology ℚ (TopCat.of (ComplexPoint C.Q)) (2 * k) →ₗ[ℚ] ℚ,
      degree (s2e_normalEuler C.ι k c) ≠ 0 :=
  supplier_c3_numerical_of_normalized_residual_aux R C c hc I n hI F

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The last-transform conormal and the residual ruling supply the numerical
functional on the same selected component. All geometric inputs are explicit.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.6 and Sublemma 2.7;
Hartshorne, Algebraic Geometry, II.7.13 and II.8.
The hyperplane identification retains the projective coordinate change.
The penultimate frame, natural comparison and marked ruling are inputs.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.jointSelected_numerical_of_normalized_last_blowup` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_numerical_of_normalized_last_blowup
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h)
    {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    [IsIntegral W.left] [IsProjective W.hom]
    (c : letI := C.hQ; s2e_supportedClass W (s2e_componentCycle C.ι ℚ) k)
    (hc : letI := C.hQ; a3b4_IsCycleClass W.hom (s2e_componentCycle C.ι ℚ) k c)
    (Jres : (R.tower.B (Fin.last R.r)).left.IdealSheafData)
    (hnot : ¬ (C.ℓ.left.ker.support : Set (R.tower.B (Fin.last R.r)).left) ⊆ Jres.support)
    {Q₀ X : Scheme.{0}} (i₀ : Q₀ ⟶ X)
    (σ : (R.tower.B (Fin.last R.r)).left ⟶ X)
    (p : (G32Native.residualUnion C.ℓ Jres).left ⟶ Q₀)
    (sq : CategoryTheory.IsPullback p
      (G32Native.residualUnionι C.ℓ Jres).left i₀ σ)
    [IsIso (Conormal.comparisonMap i₀
      (G32Native.residualUnionι C.ℓ Jres).left σ p sq.w)]
    (e₀ : s2c_conormal i₀ ≅
      (SheafOfModules.free (R := Q₀.ringCatSheaf) (Fin k) : Q₀.Modules))
    (C₁ : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C₁.hom]
    (c₀ : Over.mk (𝟙 (Spec ↧ℂ)) ⟶ C₁) [IsClosedImmersion c₀.left]
    (g : G32Native.residualComponent (V := R.tower.B (Fin.last R.r)) Jres ⟶ C₁)
    [Smooth g.left]
    (sq₂ : CategoryTheory.IsPullback
      (G32Native.residualIntersection C.ℓ Jres).hom
      (G32Native.residualIntersectionSecond C.ℓ Jres).left c₀.left g.left)
    (I : (ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)).IdealSheafData)
    (n : Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)) ≅
      Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)))
    (hI : I.comap n.hom.left = s2e_hyperplaneIdeal k)
    (e : (G32Native.residualIntersection C.ℓ Jres).left ≅ I.subscheme)
    (he : e.hom ≫ I.subschemeι =
      (G32Native.residualIntersectionFirst C.ℓ Jres).left)
    :
    ∃ degree : Cohomology ℚ (TopCat.of (ComplexPoint C.Q)) (2 * k) →ₗ[ℚ] ℚ,
      degree (s2e_normalEuler C.ι k c) ≠ 0 :=
  supplier_c3_numerical_of_normalized_last_blowup_aux R C c hc Jres hnot i₀ σ p sq e₀ C₁ c₀ g sq₂ I n hI e he

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The last-transform conormal and the residual ruling supply the numerical
functional on the same selected component. All geometric inputs are explicit.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.6 and Sublemma 2.7;
Hartshorne, Algebraic Geometry, II.7.13 and II.8.
The stored residue index selects the hyperplane, and the coordinate
exchange supplies its normalization. The geometric inputs remain explicit.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.jointSelected_numerical_of_retained_last_blowup` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_numerical_of_retained_last_blowup
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h)
    {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    [IsIntegral W.left] [IsProjective W.hom]
    (c : letI := C.hQ; s2e_supportedClass W (s2e_componentCycle C.ι ℚ) k)
    (hc : letI := C.hQ; a3b4_IsCycleClass W.hom (s2e_componentCycle C.ι ℚ) k c)
    (Jres : (R.tower.B (Fin.last R.r)).left.IdealSheafData)
    (hnot : ¬ (C.ℓ.left.ker.support : Set (R.tower.B (Fin.last R.r)).left) ⊆ Jres.support)
    {Q₀ X : Scheme.{0}} (i₀ : Q₀ ⟶ X)
    (σ : (R.tower.B (Fin.last R.r)).left ⟶ X)
    (p : (G32Native.residualUnion C.ℓ Jres).left ⟶ Q₀)
    (sq : CategoryTheory.IsPullback p
      (G32Native.residualUnionι C.ℓ Jres).left i₀ σ)
    [IsIso (Conormal.comparisonMap i₀
      (G32Native.residualUnionι C.ℓ Jres).left σ p sq.w)]
    (e₀ : s2c_conormal i₀ ≅
      (SheafOfModules.free (R := Q₀.ringCatSheaf) (Fin k) : Q₀.Modules))
    (C₁ : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C₁.hom]
    (c₀ : Over.mk (𝟙 (Spec ↧ℂ)) ⟶ C₁) [IsClosedImmersion c₀.left]
    (g : G32Native.residualComponent (V := R.tower.B (Fin.last R.r)) Jres ⟶ C₁)
    [Smooth g.left]
    (sq₂ : CategoryTheory.IsPullback
      (G32Native.residualIntersection C.ℓ Jres).hom
      (G32Native.residualIntersectionSecond C.ℓ Jres).left c₀.left g.left)
    (j : Fin (k + 1))
    (hJ : Jres.comap C.ℓ.left = s2e_s2b_residueIdeal k j)
    :
    ∃ degree : Cohomology ℚ (TopCat.of (ComplexPoint C.Q)) (2 * k) →ₗ[ℚ] ℚ,
      degree (s2e_normalEuler C.ι k c) ≠ 0 :=
  supplier_c3_numerical_of_retained_last_blowup_aux R C c hc Jres hnot i₀ σ p sq e₀ C₁ c₀ g sq₂ j hJ

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Local lci frames of the actual total transform replace the invertibility
input in the last-blowup numerical caller, with all selected data retained.
Source: Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7;
Hartshorne, Algebraic Geometry, II.8.
The residue index is retained; the coordinate swap supplies its normalization.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.jointSelected_numerical_of_retained_lci_frames` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_numerical_of_retained_lci_frames
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h)
    {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    [IsIntegral W.left] [IsProjective W.hom]
    (c : letI := C.hQ; s2e_supportedClass W (s2e_componentCycle C.ι ℚ) k)
    (hc : letI := C.hQ; a3b4_IsCycleClass W.hom (s2e_componentCycle C.ι ℚ) k c)
    (Jres : (R.tower.B (Fin.last R.r)).left.IdealSheafData)
    (hnot : ¬ (C.ℓ.left.ker.support : Set (R.tower.B (Fin.last R.r)).left) ⊆ Jres.support)
    {Q₀ X : Scheme.{0}} (i₀ : Q₀ ⟶ X) [IsClosedImmersion i₀]
    (σ : (R.tower.B (Fin.last R.r)).left ⟶ X)
    (p : (G32Native.residualUnion C.ℓ Jres).left ⟶ Q₀)
    (sq : CategoryTheory.IsPullback p
      (G32Native.residualUnionι C.ℓ Jres).left i₀ σ)
    (hT : ∀ x : (G32Native.residualUnion C.ℓ Jres).left,
      ∃ (U : (G32Native.residualUnion C.ℓ Jres).left.Opens),
        x ∈ U ∧ IsAffine U.toScheme ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj
          (s2c_conormal (G32Native.residualUnionι C.ℓ Jres).left) ≅
          (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin k) : U.toScheme.Modules)))
    (e₀ : s2c_conormal i₀ ≅
      (SheafOfModules.free (R := Q₀.ringCatSheaf) (Fin k) : Q₀.Modules))
    (C₁ : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C₁.hom]
    (c₀ : Over.mk (𝟙 (Spec ↧ℂ)) ⟶ C₁) [IsClosedImmersion c₀.left]
    (g : G32Native.residualComponent (V := R.tower.B (Fin.last R.r)) Jres ⟶ C₁)
    [Smooth g.left]
    (sq₂ : CategoryTheory.IsPullback
      (G32Native.residualIntersection C.ℓ Jres).hom
      (G32Native.residualIntersectionSecond C.ℓ Jres).left c₀.left g.left)
    (j : Fin (k + 1))
    (hJ : Jres.comap C.ℓ.left = s2e_s2b_residueIdeal k j)
    :
    ∃ degree : Cohomology ℚ (TopCat.of (ComplexPoint C.Q)) (2 * k) →ₗ[ℚ] ℚ,
      degree (s2e_normalEuler C.ι k c) ≠ 0 :=
  supplier_c3_numerical_of_retained_lci_frames_aux R C c hc Jres hnot i₀ σ p sq hT e₀ C₁ c₀ g sq₂ j hJ

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The selected C3 geometry supplies the numerical functional.
Source: Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.jointSelected_numerical_of_c3` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
theorem supplier_c3_numerical_of_c3
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    [IsIntegral W.left] [IsProjective W.hom]
    (c : letI := C.hQ; s2e_supportedClass W (s2e_componentCycle C.ι ℚ) k)
    (hc : letI := C.hQ; a3b4_IsCycleClass W.hom (s2e_componentCycle C.ι ℚ) k c)
    (hr : 0 < R.r) :
    ∃ degree : Cohomology ℚ (TopCat.of (ComplexPoint C.Q)) (2 * k) →ₗ[ℚ] ℚ,
      degree (s2e_normalEuler C.ι k c) ≠ 0 :=
  supplier_c3_numerical_of_c3_aux R C c hc hr

/-- The zero-twist split bundle is free of the stated rank. -/
example (k a : ℕ) : pairedC3SplitBundle k a 0 = SheafOfModules.free (Fin a) := rfl

end HodgeLean.Foundations.Program.SchoenC3Tower
