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
# C3 tower steps at a supplier tower (proofs, part 2 of 2, file A of A-E)

Split of `SupplierC3TowerProofs` by dependency order: residual open covers, initial flag (bodies 1-10). The
ruling-input targets once here are in `SupplierC3TowerRulingProofs` (bodies unchanged). The public statements are in
`SupplierC3Tower`; `SupplierC3TowerProofs` re-exports files A-E (through D and E).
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

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_selected_residual_union_neighborhood_aux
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
        ((K.comap σ).ideal V ⊔ I.ideal V) := by
  dsimp only
  letI := C.sliceImmersion i.castSucc
  have hrange : (R.tower.b i).left y ∈ Set.range (C.slices i.castSucc).left := by
    have hs := hslice
    change (R.tower.b i).left y ∈ ((C.slices i.castSucc).left.ker.support : Set _) at hs
    rw [Scheme.Hom.support_ker] at hs
    rwa [(C.slices i.castSucc).left.isClosedEmbedding.isClosed_range.closure_eq] at hs
  obtain ⟨x, hx⟩ := hrange
  have hp := supplier_c3_selected_unprocessed_restrictions_aux R C i.castSucc i le_rfl
  have hKres : (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap
      (C.slices i.castSucc).left =
        s2e_s2b_residueIdeal k (C.residue.indices i) := by
    rw [Scheme.IdealSheafData.comap_sup, hp.1, hp.2, sup_idem]
  have hxH : x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support := by
    rw [← hKres, Scheme.IdealSheafData.support_comap]
    change (C.slices i.castSucc).left x ∈
      ((R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).support : Set _)
    rw [hx]
    exact hcentre
  obtain ⟨U, V₁, V₂, hxU, hcover, hcalc⟩ :=
    supplier_c3_selected_chart_union_at_point_aux R C i hi x hxH
  have hy : y ∈ V₁.1 ⊔ V₂.1 := by
    rw [hcover]
    change (R.tower.b i).left y ∈ U.1
    rwa [hx] at hxU
  rcases hy with hy | hy
  · exact ⟨V₁, hy, hcalc V₁ (Set.mem_insert _ _)⟩
  · exact ⟨V₂, hy, hcalc V₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_initial_fibre_geometry_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (hr : 0 < R.r) :
    Nonempty (SupplierC3InitialFibreGeometry R C) := by
  let γ := eqToHom (congrArg (g3_power R.Z) hdegree.symm) ≫ R.«γ»
  obtain ⟨hγ, hsurj, hquot⟩ := s2e_symmetric_quotient_reindex R.Z R.B₀
    (h + 1) (2 * k) hdegree.symm R.«γ» R.gamma_invariant R.gamma_surjective
    R.gamma_universal
  haveI : IsFinite γ.left := by dsimp only [γ, Over.comp_left]; infer_instance
  haveI : IsClosedImmersion (C.slices 0).left := C.sliceImmersion 0
  let ℓ := C.slices 0 ≫ R.tower.e₀.hom
  haveI : IsClosedImmersion ℓ.left := by dsimp only [ℓ, Over.comp_left]; infer_instance
  obtain ⟨f, hf, ⟨ef⟩, i, hi, hcomp, ⟨coords⟩⟩ := paired_c3_initial_full_fibre_marked R.Z R.B₀
    k R.r hr _ _ γ hγ hsurj hquot ℓ C.residue
  let eP := s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))
  let eB := (Over.forget (Spec ↧ℂ)).mapIso R.tower.e₀.symm
  let fibre := f.left ≫ eB.hom
  let inc := eP.hom ≫ i.left
  haveI : IsClosedImmersion f.left := hf
  haveI : IsClosedImmersion i.left := hi
  refine ⟨{
    fibre := fibre
    inclusion := inc
    fibreOver := by
      change (f.left ≫ R.tower.e₀.inv.left) ≫ (R.tower.B 0).hom = _
      rw [Category.assoc, Over.w R.tower.e₀.inv, Over.w f]
      rfl
    linearCoordinates := by
      change PairedC3ProjectiveFactorCoordinates k (k + R.r - 1) _
        (eP.inv ≫ (eP.hom ≫ i.left))
      rw [eP.inv_hom_id_assoc]
      exact coords
    fibreImmersion := inferInstance
    inclusionImmersion := inferInstance
    comp := ?_
    fullFibreFrame := s2e_conormal_target_iso f.left eB ≪≫ ef }⟩
  have heB : R.tower.e₀.hom.left ≫ R.tower.e₀.inv.left = 𝟙 _ :=
    congrArg Over.Hom.left R.tower.e₀.hom_inv_id
  change (eP.hom ≫ i.left) ≫ (f.left ≫ R.tower.e₀.inv.left) =
    eP.hom ≫ (C.slices 0).left
  have hc := congrArg (fun t => eP.hom ≫ t.left ≫ R.tower.e₀.inv.left) hcomp
  simpa only [ℓ, Over.comp_left, Category.assoc, heB, Category.comp_id] using hc

theorem supplier_c3_initial_flag_coordinate_normalization_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (hr : 0 < R.r)
    (F : SupplierC3InitialFlag R C) :
    ∃ e : ProjectiveSpace (Fin (k + R.r)) (Spec ↧ℂ) ≅
        ProjectiveSpace (Fin (k + R.r)) (Spec ↧ℂ),
      F.inclusion ≫ e.hom = pairedC3InitialCoordinateInclusion k R.r hr := by
  have hn : k + R.r - 1 + 1 = k + R.r := by omega
  obtain ⟨e, he⟩ := paired_c3_factor_coordinate_normalization_of_dimension hn _
    F.linearCoordinates (pairedC3InitialCoordinateEmbedding k R.r hr)
  refine ⟨e, ?_⟩
  have hc := congrArg (fun f => (s2_polynomialProjectiveSpaceIso ℂ
    (Fin (k + 1))).hom ≫ f) he
  simpa only [Category.assoc, Iso.hom_inv_id_assoc,
    pairedC3InitialCoordinateInclusion] using hc

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_initial_flag_exact_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (hr : 0 < R.r) :
    Nonempty (SupplierC3InitialFlag R C) := by
  obtain ⟨⟨fibre, inclusion, hover, coordinates, hfibre, hinclusion, hcomp, frame⟩⟩ :=
    supplier_c3_initial_fibre_geometry_aux R C hr
  let eP := s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))
  let qbase : pairedC3Proj k ⟶ Spec ↧ℂ :=
    eP.hom ≫ ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)
  let fbase := ProjectiveSpace.toBase (Fin (k + R.r)) (Spec ↧ℂ)
  haveI : Smooth (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)) :=
    paired_c3_projective_smooth (k + 1) (by omega)
  haveI : Smooth qbase := by
    dsimp only [qbase]
    infer_instance
  haveI : Smooth fbase := paired_c3_projective_smooth (k + R.r) (by omega)
  haveI : Smooth (R.tower.B 0).hom := R.tower.inst21 0
  have hj : inclusion ≫ fbase = qbase := by
    change inclusion ≫ ProjectiveSpace.toBase (Fin (k + R.r)) (Spec ↧ℂ) = _
    rw [← hover, ← Category.assoc, hcomp, Category.assoc, Over.w (C.slices 0)]
    rfl
  haveI : IsClosedImmersion fibre := hfibre
  haveI : IsClosedImmersion inclusion := hinclusion
  let f : (Scheme.Modules.pullback inclusion).obj (s2c_conormal fibre) ⟶
      s2c_conormal (inclusion ≫ fibre) :=
    Conormal.comparisonMap fibre (inclusion ≫ fibre) (𝟙 _) inclusion
      (by rw [Category.comp_id])
  let g : s2c_conormal (inclusion ≫ fibre) ⟶ s2c_conormal inclusion :=
    ((Scheme.Modules.pullbackId _).app (s2c_conormal (inclusion ≫ fibre))).inv ≫
      Conormal.comparisonMap (inclusion ≫ fibre) inclusion fibre (𝟙 _)
        (by rw [Category.id_comp])
  have hseq : ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).ShortExact :=
    paired_c3_smooth_conormal_flag_aux (pairedC3Proj k)
      (ProjectiveSpace (Fin (k + R.r)) (Spec ↧ℂ)) (R.tower.B 0).left
      qbase fbase (R.tower.B 0).hom fibre inclusion hover hj
  obtain ⟨w, hw⟩ := hseq
  let seq : ShortComplex (pairedC3Proj k).Modules := ShortComplex.mk f g w
  refine ⟨{
    fibre := fibre
    inclusion := inclusion
    linearCoordinates := coordinates
    fibreImmersion := hfibre
    inclusionImmersion := hinclusion
    comp := hcomp
    sequence := seq
    exact := hw
    leftTerm := Iso.refl ((Scheme.Modules.pullback inclusion).obj (s2c_conormal fibre))
    middleTerm := Iso.refl (s2c_conormal (inclusion ≫ fibre))
    stageTerm := ?_
    rightTerm := Iso.refl (s2c_conormal inclusion)
    firstMap := (Category.comp_id f).trans (Category.id_comp f).symm
    secondMap := (Category.comp_id g).trans (Category.id_comp g).symm
    fullFibreFrame := frame }⟩
  exact eqToIso (congrArg (fun a => s2c_conormal a) hcomp) ≪≫
    (s2e_conormal_source_iso (C.slices 0).left eP).symm

end HodgeLean.Foundations.Program.SchoenC3Tower
