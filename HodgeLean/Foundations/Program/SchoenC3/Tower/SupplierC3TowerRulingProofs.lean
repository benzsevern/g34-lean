module

public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerStepsProofs
public import HodgeLean.Foundations.Program.G32Native.PairedC3CoordinateConormal
public import HodgeLean.Foundations.Program.G32Native.PairedC3FactorCoordinateDimension
public import HodgeLean.Foundations.Program.G32Native.PairedC3InitialFullFibre
public import HodgeLean.Foundations.Program.G32Native.PairedC3RouteNSplitting
public import HodgeLean.Foundations.Program.G32Native.PairedC3RouteNUnionCokernel
public import HodgeLean.Foundations.Program.G32Native.PairedC3RulingPointWitness
public import HodgeLean.Foundations.Program.G32Native.PairedC3SmoothConormalFlag
public import HodgeLean.Foundations.Program.G32Native.PairedLastBlowupLciFrames
public import HodgeLean.Foundations.Program.G32Native.PairedC3RouteNComparisonCokernelFactor
public import HodgeLean.Foundations.Program.G32Native.PairedC3RouteNCokernelAmbientTransport
public import HodgeLean.Foundations.Program.G32Native.PairedResidualDiagram
public import HodgeLean.Foundations.Program.G32Native.PairedLastBlowupPresentation
public import HodgeLean.Foundations.Program.G32Native.PairedC3CoordinateInclusion
public import HodgeLean.Foundations.Program.G32Native.PairedC3CoordinateNormalization
public import HodgeLean.Foundations.Program.G32Native.PairedResidualIntersectionIdentification
public import HodgeLean.Foundations.Program.G32Native.PairedC3ResidualProduct
public import HodgeLean.Foundations.Program.G32Native.PairedC3AffineResidualRestriction
public import HodgeLean.Foundations.Program.G32Native.UnionConormalFrameTransport
public import HodgeLean.Foundations.Program.G32Native.UnionConormalComparisonMono
public import HodgeLean.Foundations.Program.G32Native.UnionConormalRestrictionExact
public import HodgeLean.Foundations.Program.G32Native.PairedLastBlowupTotalTransform
public import HodgeLean.Foundations.Program.G32Native.PairedC3PositiveTwistExtension
public import HodgeLean.Foundations.Program.G32Native.PairedC3FrameExtension
public import HodgeLean.Foundations.Program.G32Native.PairedC3FreeExtension
public import HodgeLean.Foundations.Program.G32Native.PairedConormalIsoPullback
public import HodgeLean.Foundations.Program.G32Native.PairedC3RatioNormalization
public import HodgeLean.Foundations.Library.AlgebraicGeometry.ConormalIsoComparison
public import HodgeLean.Foundations.Program.SchoenCycleStep1AffineAction

/-!
# C3 tower steps at a supplier tower (proofs: the ruling inputs)

The `_aux` lemmas that the later definitions and statements read: the selected residual and normalized residual open
covers, the selected residual and penultimate restrictions, the selected residual base, the step properties, and the
selected and direct-route parameter marked ideals. Moved here from `SupplierC3TowerProofsA`, `C` and `D` with their
bodies unchanged, so that they sit below `SupplierC3DeferredDefs`. The public statements are in `SupplierC3Tower`;
`SupplierC3TowerProofs` still re-exports them.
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
theorem supplierC3_selected_residual_open_cover_aux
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
      (⨆ j : ι × Fin 2, (D.comap (R.tower.b i).left).subschemeι ⁻¹ᵁ (V j.1 j.2).1) = ⊤ := by
  classical
  dsimp only
  let ι := {x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))) //
      x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support}
  have hdata := fun x : ι => supplier_c3_selected_last_rees_charts_aux R C i hi x.val x.property
  choose U u v hx hu hv V₁ V₂ h₁ h₂ s t hcover hrest using hdata
  let V : ι → Fin 2 → (R.tower.B i.succ).left.affineOpens :=
    fun x j => if j = 0 then V₁ x else V₂ x
  have hV (x : ι) : (V x 0).1 ⊔ (V x 1).1 = (R.tower.b i).left ⁻¹ᵁ (U x).1 := by
    simpa only [V, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)] using hcover x
  refine ⟨U, V, hx, hV, ?_, ?_⟩
  · intro x
    simp only [V, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    refine ⟨u x, v x, h₁ x, h₂ x, s x, t x, hu x, hv x, hrest x⟩
  · apply pairedC3_residual_rees_iSup (R.tower.b i).left _ (fun x => (U x).1)
      (fun x j => (V x j).1) ?_ hV
    apply pairedC3_slice_charts_cover_base (C.slices i.castSucc)
    intro x hxK
    have hp := supplier_c3_selected_unprocessed_restrictions_aux R C i.castSucc i (by rfl)
    have hxH : x.underlying ∈
        (s2e_s2b_residueIdeal k (C.residue.indices i)).support := by
      simpa only [Scheme.IdealSheafData.comap_sup, hp.1, hp.2, sup_idem] using hxK
    exact ⟨⟨x, hxH⟩, hx ⟨x, hxH⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_selected_normalized_residual_open_cover_aux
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
      (⨆ j : ι × Fin 2, (D.comap (R.tower.b i).left).subschemeι ⁻¹ᵁ (V j.1 j.2).1) = ⊤ := by
  classical
  dsimp only
  have hcov := supplierC3_selected_residual_open_cover_aux R C i hi
  obtain ⟨U, V, hx, hcover, hcharts, htop⟩ := hcov
  refine ⟨U, V, hx, hcover, ?_, htop⟩
  intro x
  have hcx := hcharts x
  obtain ⟨u, v, h₀, h₁, s, t, hu, hv, hdata⟩ := hcx
  letI : Nonempty ((C.slices i.castSucc).left ⁻¹ᵁ (U x).1) :=
    ⟨⟨x.val.underlying, by
      change (C.slices i.castSucc).left x.val.underlying ∈ (U x).1
      simpa only [Point.underlying_map] using hx x⟩⟩
  have hnorm := supplierC3_selected_affine_normalization_unit_aux R C i (U x) u v hu hv
  obtain ⟨α, hα, hunit, hbase⟩ := hnorm
  exact ⟨u, v, α, h₀, h₁, s, t, hu, hv, hα, hunit, hbase, hdata⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_selected_residual_restriction_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} (W : Over (Spec ↧ℂ))
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let σ := (R.tower.b i).left
    let i₀ := (C.slices i.castSucc).left
    (K.comap σ ⊔ i₀.ker.comap σ).comap (C.slices i.succ).left =
      s2e_s2b_residueIdeal k (C.residue.indices i) := by
  dsimp only
  have hprev := s2e_chain_unprocessed_pair_transverse_aux k R.r i.val
    (by omega) C.residue.indices
    (fun t : Fin (i.val + 1) => R.tower.B ⟨t.val, by omega⟩)
    (fun t : Fin i.val => R.tower.b ⟨t.val, by omega⟩)
    (fun t : Fin (i.val + 1) => R.tower.D ⟨t.val, by omega⟩)
    (fun t s => R.tower.htransform ⟨t.val, by omega⟩ s)
    (fun t => R.tower.hcartier ⟨t.val, by omega⟩)
    (fun t : Fin (i.val + 1) => C.slices ⟨t.val, by omega⟩)
    (fun t => C.sliceComp ⟨t.val, by omega⟩)
    C.residueIdeals i (by rfl)
  have hfac : (C.slices i.succ).left ≫ (R.tower.b i).left =
      (C.slices i.castSucc).left := congrArg Over.Hom.left (C.sliceComp i)
  rw [G32Native.pairedC3_residual_restriction (C.slices i.succ) (R.tower.b i).left
    (C.slices i.castSucc).left (𝟙 _) (by simpa only [Category.id_comp] using hfac),
    ← Scheme.IdealSheafData.comap_comp, hfac, Scheme.IdealSheafData.comap_sup]
  have h₁ : (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).comap
      (C.slices i.castSucc).left = s2e_s2b_residueIdeal k (C.residue.indices i) :=
    hprev.1
  have h₂ : (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap
      (C.slices i.castSucc).left = s2e_s2b_residueIdeal k (C.residue.indices i) :=
    hprev.2
  rw [h₁, h₂, sup_idem]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_selected_penultimate_restriction_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} (W : Over (Spec ↧ℂ))
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    K.comap (C.slices i.castSucc).left =
      s2e_s2b_residueIdeal k (C.residue.indices i) := by
  dsimp only
  have hres := supplierC3_selected_residual_restriction_aux R W eWr C i
  dsimp only at hres
  have hfac : (C.slices i.succ).left ≫ (R.tower.b i).left =
      (C.slices i.castSucc).left := congrArg Over.Hom.left (C.sliceComp i)
  rw [G32Native.pairedC3_residual_restriction (C.slices i.succ) (R.tower.b i).left
    (C.slices i.castSucc).left (𝟙 _) (by simpa only [Category.id_comp] using hfac),
    ← Scheme.IdealSheafData.comap_comp, hfac] at hres
  exact hres

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_selected_residual_base_smooth_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} (W : Over (Spec ↧ℂ))
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    Smooth ((K ⊔ (C.slices i.castSucc).left.ker).subschemeι ≫
      (R.tower.B i.castSucc).hom) := by
  dsimp only
  exact G32Native.pairedC3_residual_base_smooth k (by omega)
    (C.slices i.castSucc) _ (C.residue.indices i)
    (supplierC3_selected_penultimate_restriction_aux R W eWr C i)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_selected_ruling_step_properties_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) : IsDominant (R.tower.b i).left ∧ QuasiCompact (R.tower.b i).left := by
  haveI : IsDominant (R.tower.η i.succ ≫ (R.tower.b i).left) := by
    rw [R.tower.hη]
    exact R.tower.genericDominant _
  have hdom := IsDominant.of_comp (R.tower.η i.succ) (R.tower.b i).left
  haveI : QuasiCompact ((R.tower.b i).left ≫ (R.tower.B i.castSucc).hom) := by
    rw [Over.w]
    infer_instance
  exact ⟨hdom, QuasiCompact.of_comp (R.tower.b i).left (R.tower.B i.castSucc).hom⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_route_n_parameter_marked_ideal_1_aux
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
        q (C₁.t x) - 1)} := by
  letI : IsIntegral (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))).left :=
    HodgeLean.Adapters.IntersectionProductScaf_projective_integral k
  letI : Nonempty ((C.slices i.castSucc).left ⁻¹ᵁ (C₁.U x).1) :=
    ⟨⟨x.val, C₁.contains x⟩⟩
  dsimp only
  have hE := C₁.equations x
  obtain ⟨e1, e2, e3, e4, e5, hrest⟩ := hE
  obtain ⟨e6, e7, e8, e9, e10, e11⟩ := hrest
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let D := K ⊔ (C.slices i.castSucc).left.ker
  let M := D.comap (R.tower.b i).left
  let q := Ideal.Quotient.mk (M.ideal (C₁.V x 1))
  let b := pairedC3AffineResidualCoefficient (R.tower.b i).left D (C₁.U x) (C₁.V x 1) (C₁.h₁ x)
  let β := Units.map b.toMonoidHom (C₁.equations x).2.2.2.2.1.unit
  have hβ : (β : Γ((R.tower.B i.succ).left, C₁.V x 1) ⧸ M.ideal (C₁.V x 1)) =
      q (((R.tower.b i).left.appLE (C₁.U x).1 (C₁.V x 1).1 (C₁.h₁ x)).hom (C₁.α x)) := by
    change b ((C₁.equations x).2.2.2.2.1.unit :
      Γ((R.tower.B i.castSucc).left, C₁.U x) ⧸ D.ideal (C₁.U x)) = _
    rw [(C₁.equations x).2.2.2.2.1.unit_spec]
    rfl
  refine (supplierC3_selected_chart_marked_ideal_aux R C i (C₁.U x) (C₁.V x 1) (C₁.h₁ x)
    (C₁.u x) (C₁.v x) (C₁.α x) (C₁.t x)
    e1 e2 e7 e10 e11 e3).trans ?_
  exact (congrArg (fun z => Ideal.span {q (C₁.t x) - z}) hβ).symm.trans
    (pairedC3_normalized_parameter_ideal β (q (C₁.t x))).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_route_n_parameter_marked_ideal_0_aux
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
        q (C₁.s x) - 1)} := by
  letI : IsIntegral (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))).left :=
    HodgeLean.Adapters.IntersectionProductScaf_projective_integral k
  letI : Nonempty ((C.slices i.castSucc).left ⁻¹ᵁ (C₁.U x).1) :=
    ⟨⟨x.val, C₁.contains x⟩⟩
  dsimp only
  have hE := C₁.equations x
  obtain ⟨e1, e2, e3, e4, e5, hrest⟩ := hE
  obtain ⟨e6, e7, e8, e9, e10, e11⟩ := hrest
  have hp := supplier_c3_selected_unprocessed_restrictions_aux R C i.castSucc i le_rfl
  have hproper : ((R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap
      (C.slices i.castSucc).left).support ≠ ⊤ := by
    rw [hp.2]
    exact paired_c3_residue_support_proper _ _
  have hL := pairedC3_supplied_reciprocal_marked_ideal (C.slices i.castSucc).left
    (R.tower.b i).left (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩)
    (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩) hproper (C₁.U x) (C₁.V x 0) (C₁.h₀ x)
    (C₁.u x) (C₁.v x) (C₁.α x) (C₁.s x)
    e1 e2 e6 e8 e9 e3 e4 e5
  refine Eq.trans ?_ hL
  rw [C.sliceStrict i]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_selected_parameter_marked_ideal_0_aux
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
        q (C₁.s x) - 1)} := by
  letI : IsIntegral (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))).left :=
    HodgeLean.Adapters.IntersectionProductScaf_projective_integral k
  letI : Nonempty ((C.slices i.castSucc).left ⁻¹ᵁ (C₁.U x).1) :=
    ⟨⟨x.val.underlying, by
      change (C.slices i.castSucc).left x.val.underlying ∈ (C₁.U x).1
      simpa only [Point.underlying_map] using C₁.contains x⟩⟩
  dsimp only
  have hE := C₁.equations x
  obtain ⟨e1, e2, e3, e4, e5, hrest⟩ := hE
  obtain ⟨e6, e7, e8, e9, e10, e11⟩ := hrest
  have hp := supplier_c3_selected_unprocessed_restrictions_aux R C i.castSucc i le_rfl
  have hproper : ((R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap
      (C.slices i.castSucc).left).support ≠ ⊤ := by
    rw [hp.2]
    exact paired_c3_residue_support_proper _ _
  have hL := pairedC3_supplied_reciprocal_marked_ideal (C.slices i.castSucc).left
    (R.tower.b i).left (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩)
    (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩) hproper (C₁.U x) (C₁.V x 0) (C₁.h₀ x)
    (C₁.u x) (C₁.v x) (C₁.α x) (C₁.s x)
    e1 e2 e6 e8 e9 e3 e4 e5
  refine Eq.trans ?_ hL
  rw [C.sliceStrict i]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_selected_parameter_marked_ideal_1_aux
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
        q (C₁.t x) - 1)} := by
  letI : IsIntegral (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))).left :=
    HodgeLean.Adapters.IntersectionProductScaf_projective_integral k
  letI : Nonempty ((C.slices i.castSucc).left ⁻¹ᵁ (C₁.U x).1) :=
    ⟨⟨x.val.underlying, by
      change (C.slices i.castSucc).left x.val.underlying ∈ (C₁.U x).1
      simpa only [Point.underlying_map] using C₁.contains x⟩⟩
  dsimp only
  have hE := C₁.equations x
  obtain ⟨e1, e2, e3, e4, e5, hrest⟩ := hE
  obtain ⟨e6, e7, e8, e9, e10, e11⟩ := hrest
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let D := K ⊔ (C.slices i.castSucc).left.ker
  let M := D.comap (R.tower.b i).left
  let q := Ideal.Quotient.mk (M.ideal (C₁.V x 1))
  let b := pairedC3AffineResidualCoefficient (R.tower.b i).left D (C₁.U x) (C₁.V x 1) (C₁.h₁ x)
  let β := Units.map b.toMonoidHom (C₁.equations x).2.2.2.2.1.unit
  have hβ : (β : Γ((R.tower.B i.succ).left, C₁.V x 1) ⧸ M.ideal (C₁.V x 1)) =
      q (((R.tower.b i).left.appLE (C₁.U x).1 (C₁.V x 1).1 (C₁.h₁ x)).hom (C₁.α x)) := by
    change b ((C₁.equations x).2.2.2.2.1.unit :
      Γ((R.tower.B i.castSucc).left, C₁.U x) ⧸ D.ideal (C₁.U x)) = _
    rw [(C₁.equations x).2.2.2.2.1.unit_spec]
    rfl
  refine (supplierC3_selected_chart_marked_ideal_aux R C i (C₁.U x) (C₁.V x 1) (C₁.h₁ x)
    (C₁.u x) (C₁.v x) (C₁.α x) (C₁.t x)
    e1 e2 e7 e10 e11 e3).trans ?_
  exact (congrArg (fun z => Ideal.span {q (C₁.t x) - z}) hβ).symm.trans
    (pairedC3_normalized_parameter_ideal β (q (C₁.t x))).symm

end HodgeLean.Foundations.Program.SchoenC3Tower
