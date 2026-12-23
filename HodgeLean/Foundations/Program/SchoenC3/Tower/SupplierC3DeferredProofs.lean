module

public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3DeferredDefs
public import HodgeLean.Foundations.Program.G32Native.PairedC3CanonicalIntersectionFibre
public import HodgeLean.Foundations.Program.G32Native.PairedC3ProjectiveMarkedPoint
public import HodgeLean.Foundations.Program.G32Native.PairedC3ProjectiveParameterSmooth
public import HodgeLean.Foundations.Program.G32Native.PairedC3RatioOverlapComparison
public import HodgeLean.Foundations.Program.G32Native.PairedC3QuotientRulingAssembly
public import HodgeLean.Foundations.Program.G32Native.PairedC3SuppliedScaledSmooth
public import HodgeLean.Foundations.Program.G32Native.PairedC3ResidueSupport

/-!
# Deferred C3 ruling steps at a supplier tower (proofs)

One `_aux` statement per deferred statement, each following its G32 original; the public statements are in
`SupplierC3Deferred`.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Program.ResidueSelected
open AlgebraicGeometry.RamifiedNormalization.StageFour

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
theorem supplierC3_selected_ruling_overlap_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let M := (K ⊔ (C.slices i.castSucc).left.ker).comap (R.tower.b i).left
    let A := supplierC3SelectedRulingCharts R C i hi
    let U := pairedC3ResidualQuotientCover.{0,0,0} M A.V A.covers
    ∀ j k, pullback.fst (U.f j) (U.f k) ≫ (A.map j).left =
      pullback.snd _ _ ≫ (A.map k).left := by
  classical
  dsimp only
  letI : IsIntegral (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))).left :=
    HodgeLean.Adapters.IntersectionProductScaf_projective_integral k
  have hstep := supplierC3_selected_ruling_step_properties_aux R C i
  letI : IsDominant (R.tower.b i).left := hstep.1
  letI : QuasiCompact (R.tower.b i).left := hstep.2
  have hp := supplier_c3_selected_unprocessed_restrictions_aux R C i.castSucc i le_rfl
  have hproper₀ : ((R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).comap
      (C.slices i.castSucc).left).support ≠ ⊤ := by
    rw [hp.1]
    exact paired_c3_residue_support_proper k (C.residue.indices i)
  have hproper₁ : ((R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap
      (C.slices i.castSucc).left).support ≠ ⊤ := by
    rw [hp.2]
    exact paired_c3_residue_support_proper k (C.residue.indices i)
  intro j k
  exact PairedC3AffineRatioData.overlap_comparison hproper₀ hproper₁
    ((supplierC3SelectedRatioAtlas R C i hi).chart j)
    ((supplierC3SelectedRatioAtlas R C i hi).chart k)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_selected_ruling_chart_smooth_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let M := (K ⊔ (C.slices i.castSucc).left.ker).comap (R.tower.b i).left
    let A := supplierC3SelectedRulingCharts R C i hi
    let U := pairedC3ResidualQuotientCover.{0,0,0} M A.V A.covers
    ∀ j, Smooth (A.map j).left := by
  classical
  let C₁ := supplierC3SelectedRulingParameters R C i hi
  let U := C₁.U
  let V := C₁.V
  let u := C₁.u
  let v := C₁.v
  let h₀ := C₁.h₀
  let h₁ := C₁.h₁
  let s := C₁.s
  let t := C₁.t
  let hdata := C₁.equations
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let Dm := K ⊔ (C.slices i.castSucc).left.ker
  let M := Dm.comap (R.tower.b i).left
  have hbase : Smooth (Dm.subschemeι ≫ (R.tower.B i.castSucc).hom) :=
    supplierC3_selected_residual_base_smooth_aux R W eWr C i
  have huM x : u x ∈ Dm.ideal (U x) := by
    apply (show R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ≤ Dm from
      le_sup_of_le_left le_sup_left) (U x)
    rw [(hdata x).1]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hvM x : v x ∈ Dm.ideal (U x) := by
    apply (show R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩ ≤ Dm from
      le_sup_of_le_left le_sup_right) (U x)
    rw [(hdata x).2.1]
    exact Ideal.subset_span (Set.mem_singleton _)
  dsimp only
  intro j
  rcases j with ⟨x, k⟩
  refine Fin.cases ?_ (fun l => ?_) k
  · let base := pairedC3AffineResidualCoefficient (R.tower.b i).left Dm (U x) (V x 0) (h₀ x)
    let β := Units.map base.toMonoidHom (hdata x).2.2.2.2.1.unit
    change Smooth (pairedC3ResidualProjectiveMap (R.tower.B i.succ) M (V x 0) 0
      ((β : Γ((R.tower.B i.succ).left, V x 0) ⧸ M.ideal (V x 0)) *
        Ideal.Quotient.mk (M.ideal (V x 0)) (s x))).left
    letI := pairedC3SpecAlgebra (M.subschemeCover.f (V x 0) ≫
      M.subschemeι ≫ (R.tower.B i.succ).hom)
    dsimp only [pairedC3ResidualProjectiveMap, Over.homMk_left]
    apply pairedC3_projective_parameter_smooth
    exact pairedC3_supplied_scaled_smooth _ _ (R.tower.b i) Dm (U x) (V x 0) (h₀ x)
      (u x) (v x) (huM x) (hvM x) (s x)
      (hdata x).2.2.2.2.2.2.2.1 (hdata x).2.2.2.2.2.2.2.2.1
      (hdata x).2.2.2.2.1.unit hbase
  · have hl : l = 0 := Subsingleton.elim _ _
    subst l
    let base := pairedC3AffineResidualCoefficient (R.tower.b i).left Dm (U x) (V x 1) (h₁ x)
    let β := Units.map base.toMonoidHom (hdata x).2.2.2.2.1.unit
    change Smooth (pairedC3ResidualProjectiveMap (R.tower.B i.succ) M (V x 1) 1
      ((↑β⁻¹ : Γ((R.tower.B i.succ).left, V x 1) ⧸ M.ideal (V x 1)) *
        Ideal.Quotient.mk (M.ideal (V x 1)) (t x))).left
    letI := pairedC3SpecAlgebra (M.subschemeCover.f (V x 1) ≫
      M.subschemeι ≫ (R.tower.B i.succ).hom)
    dsimp only [pairedC3ResidualProjectiveMap, Over.homMk_left]
    apply pairedC3_projective_parameter_smooth
    exact pairedC3_supplied_scaled_smooth _ _ (R.tower.b i) Dm (U x) (V x 1) (h₁ x)
      (v x) (u x) (hvM x) (huM x) (t x)
      (hdata x).2.2.2.2.2.2.2.2.2.1 (hdata x).2.2.2.2.2.2.2.2.2.2
      (hdata x).2.2.2.2.1.unit⁻¹ hbase

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_selected_ruling_chart_marked_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let M := (K ⊔ (C.slices i.castSucc).left.ker).comap (R.tower.b i).left
    let A := supplierC3SelectedRulingCharts R C i hi
    let U := pairedC3ResidualQuotientCover.{0,0,0} M A.V A.covers
    let a := (residualIntersection (C.slices i.succ) M).hom
    let b := (residualIntersectionSecond (C.slices i.succ) M).left
    ∀ j, IsPullback (U.pullbackHom b j) ((U.pullback₁ b).f j ≫ a)
      (A.map j).left (projectiveLineChart 1 (1 : ℂ)).left := by
  classical
  let C₁ := supplierC3SelectedRulingParameters R C i hi
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let Dm := K ⊔ (C.slices i.castSucc).left.ker
  let M := Dm.comap (R.tower.b i).left
  dsimp only
  intro j
  rcases j with ⟨x, k⟩
  refine Fin.cases ?_ (fun l => ?_) k
  · let base := pairedC3AffineResidualCoefficient (R.tower.b i).left Dm (C₁.U x) (C₁.V x 0) (C₁.h₀ x)
    let β := Units.map base.toMonoidHom (C₁.equations x).2.2.2.2.1.unit
    let z := (↑β : Γ((R.tower.B i.succ).left, C₁.V x 0) ⧸ M.ideal (C₁.V x 0)) *
      Ideal.Quotient.mk (M.ideal (C₁.V x 0)) (C₁.s x)
    letI := pairedC3SpecAlgebra (M.subschemeCover.f (C₁.V x 0) ≫
      M.subschemeι ≫ (R.tower.B i.succ).hom)
    have h := pairedC3_canonical_intersection_fibre (R.tower.B i.succ)
      (C.slices i.succ).left.ker M (C₁.V x 0) 0 z
      (supplierC3_selected_parameter_marked_ideal_0_aux R C i C₁ x)
    rw [pairedC3_projective_marked_chart_eq] at h
    exact h
  · have hl : l = 0 := Subsingleton.elim _ _
    subst l
    let base := pairedC3AffineResidualCoefficient (R.tower.b i).left Dm (C₁.U x) (C₁.V x 1) (C₁.h₁ x)
    let β := Units.map base.toMonoidHom (C₁.equations x).2.2.2.2.1.unit
    let z := (↑β⁻¹ : Γ((R.tower.B i.succ).left, C₁.V x 1) ⧸ M.ideal (C₁.V x 1)) *
      Ideal.Quotient.mk (M.ideal (C₁.V x 1)) (C₁.t x)
    letI := pairedC3SpecAlgebra (M.subschemeCover.f (C₁.V x 1) ≫
      M.subschemeι ≫ (R.tower.B i.succ).hom)
    have h := pairedC3_canonical_intersection_fibre (R.tower.B i.succ)
      (C.slices i.succ).left.ker M (C₁.V x 1) 1 z
      (supplierC3_selected_parameter_marked_ideal_1_aux R C i C₁ x)
    rw [pairedC3_projective_marked_chart_eq] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_selected_marked_ruling_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let M := (K ⊔ (C.slices i.castSucc).left.ker).comap (R.tower.b i).left
    ∃ g : residualComponent (V := R.tower.B i.succ) M ⟶ projectiveLine,
      Smooth g.left ∧ IsPullback
        (residualIntersection (C.slices i.succ) M).hom
        (residualIntersectionSecond (C.slices i.succ) M).left
        (projectiveLineChart 1 (1 : ℂ)).left g.left := by
  dsimp only
  let A := supplierC3SelectedRulingCharts R C i hi
  exact pairedC3_quotient_ruling_assembly _ _ projectiveLine A.V A.covers
    (fun j => (A.map j).left) (supplierC3_selected_ruling_overlap_aux R C i hi)
    (fun j => Over.w (A.map j)) (supplierC3_selected_ruling_chart_smooth_aux R C i hi)
    _ _ _ (supplierC3_selected_ruling_chart_marked_aux R C i hi)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_route_n_ruling_overlap_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let M := (K ⊔ (C.slices i.castSucc).left.ker).comap (R.tower.b i).left
    let A := supplierC3RouteNRulingCharts R C i
    let U := pairedC3ResidualQuotientCover.{0,0,0} M A.V A.covers
    ∀ j k, pullback.fst (U.f j) (U.f k) ≫ (A.map j).left =
      pullback.snd _ _ ≫ (A.map k).left := by
  classical
  dsimp only
  letI : IsIntegral (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))).left :=
    HodgeLean.Adapters.IntersectionProductScaf_projective_integral k
  have hstep := supplierC3_selected_ruling_step_properties_aux R C i
  letI : IsDominant (R.tower.b i).left := hstep.1
  letI : QuasiCompact (R.tower.b i).left := hstep.2
  have hp := supplier_c3_selected_unprocessed_restrictions_aux R C i.castSucc i le_rfl
  have hproper₀ : ((R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).comap
      (C.slices i.castSucc).left).support ≠ ⊤ := by
    rw [hp.1]
    exact paired_c3_residue_support_proper k (C.residue.indices i)
  have hproper₁ : ((R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap
      (C.slices i.castSucc).left).support ≠ ⊤ := by
    rw [hp.2]
    exact paired_c3_residue_support_proper k (C.residue.indices i)
  intro j k
  exact PairedC3AffineRatioData.overlap_comparison hproper₀ hproper₁
    ((supplierC3RouteNRatioAtlas R C i).chart j)
    ((supplierC3RouteNRatioAtlas R C i).chart k)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_route_n_ruling_chart_smooth_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let M := (K ⊔ (C.slices i.castSucc).left.ker).comap (R.tower.b i).left
    let A := supplierC3RouteNRulingCharts R C i
    let U := pairedC3ResidualQuotientCover.{0,0,0} M A.V A.covers
    ∀ j, Smooth (A.map j).left := by
  classical
  let C₁ := supplierC3RouteNRulingParameters R C i
  let U := C₁.U
  let V := C₁.V
  let u := C₁.u
  let v := C₁.v
  let h₀ := C₁.h₀
  let h₁ := C₁.h₁
  let s := C₁.s
  let t := C₁.t
  let hdata := C₁.equations
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let Dm := K ⊔ (C.slices i.castSucc).left.ker
  let M := Dm.comap (R.tower.b i).left
  have hbase : Smooth (Dm.subschemeι ≫ (R.tower.B i.castSucc).hom) :=
    supplierC3_route_n_residual_base_smooth_aux R C i
  have huM x : u x ∈ Dm.ideal (U x) := by
    apply (show R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ≤ Dm from
      le_sup_of_le_left le_sup_left) (U x)
    rw [(hdata x).1]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hvM x : v x ∈ Dm.ideal (U x) := by
    apply (show R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩ ≤ Dm from
      le_sup_of_le_left le_sup_right) (U x)
    rw [(hdata x).2.1]
    exact Ideal.subset_span (Set.mem_singleton _)
  dsimp only
  intro j
  rcases j with ⟨x, k⟩
  refine Fin.cases ?_ (fun l => ?_) k
  · let base := pairedC3AffineResidualCoefficient (R.tower.b i).left Dm (U x) (V x 0) (h₀ x)
    let β := Units.map base.toMonoidHom (hdata x).2.2.2.2.1.unit
    change Smooth (pairedC3ResidualProjectiveMap (R.tower.B i.succ) M (V x 0) 0
      ((β : Γ((R.tower.B i.succ).left, V x 0) ⧸ M.ideal (V x 0)) *
        Ideal.Quotient.mk (M.ideal (V x 0)) (s x))).left
    letI := pairedC3SpecAlgebra (M.subschemeCover.f (V x 0) ≫
      M.subschemeι ≫ (R.tower.B i.succ).hom)
    dsimp only [pairedC3ResidualProjectiveMap, Over.homMk_left]
    apply pairedC3_projective_parameter_smooth
    exact pairedC3_supplied_scaled_smooth _ _ (R.tower.b i) Dm (U x) (V x 0) (h₀ x)
      (u x) (v x) (huM x) (hvM x) (s x)
      (hdata x).2.2.2.2.2.2.2.1 (hdata x).2.2.2.2.2.2.2.2.1
      (hdata x).2.2.2.2.1.unit hbase
  · have hl : l = 0 := Subsingleton.elim _ _
    subst l
    let base := pairedC3AffineResidualCoefficient (R.tower.b i).left Dm (U x) (V x 1) (h₁ x)
    let β := Units.map base.toMonoidHom (hdata x).2.2.2.2.1.unit
    change Smooth (pairedC3ResidualProjectiveMap (R.tower.B i.succ) M (V x 1) 1
      ((↑β⁻¹ : Γ((R.tower.B i.succ).left, V x 1) ⧸ M.ideal (V x 1)) *
        Ideal.Quotient.mk (M.ideal (V x 1)) (t x))).left
    letI := pairedC3SpecAlgebra (M.subschemeCover.f (V x 1) ≫
      M.subschemeι ≫ (R.tower.B i.succ).hom)
    dsimp only [pairedC3ResidualProjectiveMap, Over.homMk_left]
    apply pairedC3_projective_parameter_smooth
    exact pairedC3_supplied_scaled_smooth _ _ (R.tower.b i) Dm (U x) (V x 1) (h₁ x)
      (v x) (u x) (hvM x) (huM x) (t x)
      (hdata x).2.2.2.2.2.2.2.2.2.1 (hdata x).2.2.2.2.2.2.2.2.2.2
      (hdata x).2.2.2.2.1.unit⁻¹ hbase

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_route_n_ruling_chart_marked_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let M := (K ⊔ (C.slices i.castSucc).left.ker).comap (R.tower.b i).left
    let A := supplierC3RouteNRulingCharts R C i
    let U := pairedC3ResidualQuotientCover.{0,0,0} M A.V A.covers
    let a := (residualIntersection (C.slices i.succ) M).hom
    let b := (residualIntersectionSecond (C.slices i.succ) M).left
    ∀ j, IsPullback (U.pullbackHom b j) ((U.pullback₁ b).f j ≫ a)
      (A.map j).left (projectiveLineChart 1 (1 : ℂ)).left := by
  classical
  let C₁ := supplierC3RouteNRulingParameters R C i
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let Dm := K ⊔ (C.slices i.castSucc).left.ker
  let M := Dm.comap (R.tower.b i).left
  dsimp only
  intro j
  rcases j with ⟨x, k⟩
  refine Fin.cases ?_ (fun l => ?_) k
  · let base := pairedC3AffineResidualCoefficient (R.tower.b i).left Dm (C₁.U x) (C₁.V x 0) (C₁.h₀ x)
    let β := Units.map base.toMonoidHom (C₁.equations x).2.2.2.2.1.unit
    let z := (↑β : Γ((R.tower.B i.succ).left, C₁.V x 0) ⧸ M.ideal (C₁.V x 0)) *
      Ideal.Quotient.mk (M.ideal (C₁.V x 0)) (C₁.s x)
    letI := pairedC3SpecAlgebra (M.subschemeCover.f (C₁.V x 0) ≫
      M.subschemeι ≫ (R.tower.B i.succ).hom)
    have h := pairedC3_canonical_intersection_fibre (R.tower.B i.succ)
      (C.slices i.succ).left.ker M (C₁.V x 0) 0 z
      (supplierC3_route_n_parameter_marked_ideal_0_aux R C i C₁ x)
    rw [pairedC3_projective_marked_chart_eq] at h
    exact h
  · have hl : l = 0 := Subsingleton.elim _ _
    subst l
    let base := pairedC3AffineResidualCoefficient (R.tower.b i).left Dm (C₁.U x) (C₁.V x 1) (C₁.h₁ x)
    let β := Units.map base.toMonoidHom (C₁.equations x).2.2.2.2.1.unit
    let z := (↑β⁻¹ : Γ((R.tower.B i.succ).left, C₁.V x 1) ⧸ M.ideal (C₁.V x 1)) *
      Ideal.Quotient.mk (M.ideal (C₁.V x 1)) (C₁.t x)
    letI := pairedC3SpecAlgebra (M.subschemeCover.f (C₁.V x 1) ≫
      M.subschemeι ≫ (R.tower.B i.succ).hom)
    have h := pairedC3_canonical_intersection_fibre (R.tower.B i.succ)
      (C.slices i.succ).left.ker M (C₁.V x 1) 1 z
      (supplierC3_route_n_parameter_marked_ideal_1_aux R C i C₁ x)
    rw [pairedC3_projective_marked_chart_eq] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplierC3_route_n_marked_ruling_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let M := (K ⊔ (C.slices i.castSucc).left.ker).comap (R.tower.b i).left
    ∃ g : residualComponent (V := R.tower.B i.succ) M ⟶ projectiveLine,
      Smooth g.left ∧ IsPullback
        (residualIntersection (C.slices i.succ) M).hom
        (residualIntersectionSecond (C.slices i.succ) M).left
        (projectiveLineChart 1 (1 : ℂ)).left g.left := by
  dsimp only
  let A := supplierC3RouteNRulingCharts R C i
  exact pairedC3_quotient_ruling_assembly _ _ projectiveLine A.V A.covers
    (fun j => (A.map j).left) (supplierC3_route_n_ruling_overlap_aux R C i)
    (fun j => Over.w (A.map j)) (supplierC3_route_n_ruling_chart_smooth_aux R C i)
    _ _ _ (supplierC3_route_n_ruling_chart_marked_aux R C i)

end HodgeLean.Foundations.Program.SchoenC3Tower
