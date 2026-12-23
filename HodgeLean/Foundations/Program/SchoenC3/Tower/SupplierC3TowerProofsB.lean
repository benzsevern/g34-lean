module

public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerProofsA
public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3DeferredProofs

/-!
# C3 tower steps at a supplier tower (proofs, part 2 of 2, file B of A-E)

Split of `SupplierC3TowerProofs` by dependency order: Route N steps. It imports `SupplierC3DeferredProofs`, so the body
`supplier_c3_route_n_intersection_conormal_unit_aux` (and, through C, `supplier_c3_selected_final_geometry_aux` in D)
can use the deferred ruling statements. The public statements are in `SupplierC3Tower`; `SupplierC3TowerProofs`
re-exports files A-E (through D and E).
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

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_initial_flag_linear_conormal_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) (hr : 0 < R.r)
    (F : SupplierC3InitialFlag R C) :
    Nonempty (s2c_conormal F.inclusion ≅ pairedC3SplitBundle k 0 (R.r - 1)) := by
  obtain ⟨e, he⟩ := supplier_c3_initial_flag_coordinate_normalization_aux R C hr F
  obtain ⟨c⟩ := paired_c3_initial_coordinate_conormal_aux k R.r hr
  exact ⟨(s2e_ambientIsoConormalIso F.inclusion e.hom).symm ≪≫
    eqToIso (congrArg s2c_conormal he) ≪≫ c⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_route_n_initial_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (hr : 0 < R.r) :
    Nonempty (supplierC3StageConormal C 0 ≅
      pairedC3SplitBundle k (k + 1 - R.r) (R.r - 1)) := by
  obtain ⟨F⟩ := supplier_c3_initial_flag_exact_aux R C hr
  obtain ⟨eN⟩ := supplier_c3_initial_flag_linear_conormal_aux R C hr F
  let e₁ := F.leftTerm ≪≫ F.fibreFrame
  let e₃ := F.rightTerm ≪≫ eN
  obtain ⟨s, hs⟩ := paired_c3_positive_twist_extension_section_aux
    k (k + 1 - R.r) (R.r - 1) F.sequence F.exact e₁ e₃
  exact ⟨F.stageTerm.symm ≪≫ pairedC3PositiveTwistExtensionFrame
    k (k + 1 - R.r) (R.r - 1) F.sequence F.exact e₁ e₃ s hs⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_route_n_intersection_conormal_unit_aux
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
      (SheafOfModules.unit Z.left.ringCatSheaf : Z.left.Modules)) := by
  letI := C.sliceImmersion i.succ
  dsimp only
  have hm := supplierC3_route_n_marked_ruling_aux R C i
  dsimp only at hm
  rw [Scheme.IdealSheafData.comap_sup] at hm
  obtain ⟨g, hg, hsquare⟩ := hm
  letI : Smooth g.left := hg
  exact pairedC3_projective_ruling_conormal_unit _ g.left _ hsquare

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_route_n_total_transform_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let σ := (R.tower.b i).left
    let I := (C.slices i.castSucc).left.ker.comap σ
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    I = (C.slices i.succ).left.ker ⊓ (K.comap σ ⊔ I) := by
  dsimp only
  letI : IsIntegral (Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))).left :=
    HodgeLean.Adapters.IntersectionProductScaf_projective_integral k
  letI := C.sliceImmersion i.castSucc
  obtain ⟨e, he, _⟩ := supplier_c3_selected_off_centre_iso_aux R C i
  rw [C.sliceStrict i]
  apply paired_c3_global_union (C.slices i.castSucc).left (R.tower.b i).left
    (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩)
    _ (fun _ => Iff.rfl) e he
  intro y hs hk
  obtain ⟨V, hy, hV⟩ := supplier_c3_route_n_union_neighborhood_aux R C i y hs hk
  refine ⟨V, hy, ?_⟩
  rwa [← C.sliceStrict i]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open AlgebraicGeometry.Conormal in
theorem supplier_c3_route_n_residual_cokernel_aux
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
            (s2c_conormal (residualIntersectionSecond (C.slices i.succ) (E ⊔ I)).left))) := by
  letI := C.sliceImmersion i.castSucc
  letI := C.sliceImmersion i.succ
  letI : IsLocallyNoetherian (R.tower.B i.succ).left :=
    LocallyOfFiniteType.isLocallyNoetherian (R.tower.B i.succ).hom
  dsimp only
  let PP := ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)
  let σ := (R.tower.b i).left
  let i₀ := (C.slices i.castSucc).left
  let i₁ := (C.slices i.succ).left
  let I := i₀.ker.comap σ
  let t := I.subschemeι
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let L := K.comap σ ⊔ I
  let s₁ := (residualIntersectionFirst (C.slices i.succ) L).left
  let s₂ := (residualIntersectionSecond (C.slices i.succ) L).left
  obtain ⟨p, a, sq, ha, hap⟩ := supplier_c3_route_n_total_square_aux R C i
  obtain ⟨p₀, sq₀, hcomp⟩ := supplier_c3_route_n_total_ideal_comparison_aux R C i
  haveI : IsIso ((Scheme.Modules.pullback i₁).map (idealPullbackMap i₀ t σ p sq.w)) := by
    rw [← idealPullbackMap_eq_of_ambient i₀ t σ p₀ p sq₀.w sq.w]
    exact hcomp
  let m := idealPullbackMap i₀ t σ p sq.w
  haveI : IsIso ((Scheme.Modules.pullback i₁).map ((Scheme.Modules.pullback (𝟙 _)).map m)) :=
    (NatIso.isIso_map_iff
      (Functor.isoWhiskerRight (Scheme.Modules.pullbackId (R.tower.B i.succ).left)
        (Scheme.Modules.pullback i₁)) m).mpr
      (by change IsIso ((Scheme.Modules.pullback i₁).map (idealPullbackMap i₀ t σ p sq.w))
          infer_instance)
  have hc : i₁ ≫ σ = i₀ := congrArg Over.Hom.left (C.sliceComp i)
  have hcc : (a ≫ p) ≫ i₀ = i₁ ≫ ((𝟙 _) ≫ σ) := by
    rw [hap, Category.id_comp, Category.id_comp, hc]
  have hunion : t.ker = i₁.ker ⊓ L.subschemeι.ker := by
    change I.subschemeι.ker = i₁.ker ⊓ L.subschemeι.ker
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
    exact supplier_c3_route_n_total_transform_aux R C i
  have hs : s₁ ≫ i₁ = s₂ ≫ L.subschemeι :=
    congrArg Over.Hom.left (residualIntersection_square (C.slices i.succ) L)
  have hfac : s₁ ≫ i₁ = (i₁.ker ⊔ L).subschemeι :=
    residualIntersectionFirst_fac (C.slices i.succ) L
  have hinter : (s₁ ≫ i₁).ker = i₁.ker ⊔ L.subschemeι.ker := by
    rw [hfac, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι]
  let eUnion := pairedUnionConormalCokernelIso t i₁ L.subschemeι a s₁ s₂ ha hs hunion hinter
  let eFull := pairedConormalCompositeCokernelIso i₀ t i₁ σ (𝟙 _) p a sq.w
    (ha.trans (Category.comp_id i₁).symm) hcc
  let hNative := (Category.id_comp i₀).trans hc.symm
  let native := comparisonMap i₀ i₁ σ (𝟙 PP) hNative
  let eNative := pairedConormalCokernelIsoOfAmbient i₀ i₁ σ ((𝟙 _) ≫ σ)
      (Category.id_comp σ).symm (𝟙 PP) (a ≫ p) hNative hcc ≪≫ eFull ≪≫ eUnion
  let raw := ((Scheme.Modules.pullbackId PP).app (s2c_conormal i₀)).inv ≫ native
  let eRaw := cokernel.mapIso raw native ((Scheme.Modules.pullbackId PP).app
      (s2c_conormal i₀)).symm (Iso.refl _) (by
        simp only [raw, Iso.refl_hom, Category.comp_id, Iso.symm_hom])
  let F := Scheme.Modules.pullback (s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))).hom
  letI := (Scheme.Modules.pullbackPushforwardAdjunction
    (s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))).hom).leftAdjoint_preservesColimits
  exact ⟨(PreservesCokernel.iso F raw).symm ≪≫ F.mapIso (eRaw ≪≫ eNative)⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_route_n_hyperplane_cokernel_of_unit_aux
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
        pairedC3HyperplaneQuotient k (C.residue.indices i)) := by
  letI := C.sliceImmersion i.succ
  dsimp only
  intro eUnit
  obtain ⟨eC⟩ := supplier_c3_route_n_residual_cokernel_aux R C i
  obtain ⟨eH⟩ := supplier_c3_route_n_intersection_structure_aux R C i
  let E := (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap (R.tower.b i).left
  let I := (C.slices i.castSucc).left.ker.comap (R.tower.b i).left
  let a := (residualIntersectionFirst (C.slices i.succ) (E ⊔ I)).left
  let F := Scheme.Modules.pullback (s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))).hom
  exact ⟨eC ≪≫ F.mapIso ((Scheme.Modules.pushforward a).mapIso eUnit) ≪≫ eH⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_route_n_hyperplane_cokernel_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 < R.r) :
    Nonempty (cokernel (supplierC3StageComparison C i) ≅
      pairedC3HyperplaneQuotient k (C.residue.indices i)) := by
  obtain ⟨eUnit⟩ := supplier_c3_route_n_intersection_conormal_unit_aux R C i
  exact supplier_c3_route_n_hyperplane_cokernel_of_unit_aux R C i eUnit

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open AlgebraicGeometry.Conormal in
theorem supplier_c3_route_n_comparison_mono_of_total_ideal_aux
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
    Mono (supplierC3StageComparison C i) := by
  let PP := ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)
  letI : IsIntegral PP := HodgeLean.Adapters.IntersectionProductScaf_projective_integral k
  letI : IsIntegral (Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))).left :=
    HodgeLean.Adapters.IntersectionProductScaf_projective_integral k
  letI := C.sliceImmersion i.castSucc
  letI := C.sliceImmersion i.succ
  letI := C.residue.curve
  let σ := (R.tower.b i).left
  let i₀ := (C.slices i.castSucc).left
  let i₁ := (C.slices i.succ).left
  let I := i₀.ker.comap σ
  let t := I.subschemeι
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let L := K.comap σ ⊔ I
  obtain ⟨p₀, a, _, ha, _⟩ := supplier_c3_route_n_total_square_aux R C i
  have hc : i₁ ≫ σ = i₀ := congrArg Over.Hom.left (C.sliceComp i)
  have hap : a ≫ p = 𝟙 PP := by
    apply (cancel_mono i₀).mp
    rw [Category.assoc, sq.w, ← Category.assoc, ha, hc, Category.id_comp]
  let γ : g3_power R.Z (2 * k) ⟶ R.B₀ :=
    eqToHom (congrArg (g3_power R.Z) hdegree.symm) ≫ R.«γ»
  letI : IsFinite γ.left := by dsimp only [γ, Over.comp_left]; infer_instance
  have hsurj : Function.Surjective (Point.map γ) := by
    obtain ⟨_, hs, _⟩ := s2e_symmetric_quotient_reindex R.Z R.B₀
      (h + 1) (2 * k) hdegree.symm R.«γ» R.gamma_invariant R.gamma_surjective
      R.gamma_universal
    exact hs
  haveI := hcomp
  have hcc : (a ≫ p) ≫ i₀ = i₁ ≫ ((𝟙 _) ≫ σ) := by
    rw [hap, Category.id_comp, Category.id_comp, hc]
  have hm : Mono (comparisonMap i₀ i₁ ((𝟙 _) ≫ σ) (a ≫ p) hcc) := by
    apply paired_conormal_union_composite_mono i₀ t i₁ L.subschemeι σ p a sq.w ha hcc
      (by change I.subschemeι.ker = i₁.ker ⊓ L.subschemeι.ker
          rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
          exact supplier_c3_route_n_total_transform_aux R C i)
      (by simpa only [Scheme.IdealSheafData.range_subschemeι] using
        supplier_c3_route_n_component_noncontainment_aux R C i) k
    intro x
    obtain ⟨U₀, hx₀, ⟨e₀⟩⟩ := paired_retained_slice_conormal_frames R.Z R.B₀ k R.r
      γ hsurj R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hcartier R.tower.hblowup
      i.castSucc (C.slices i.castSucc) x
    obtain ⟨U₁, hx₁, ⟨e₁⟩⟩ := paired_retained_slice_conormal_frames R.Z R.B₀ k R.r
      γ hsurj R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hcartier R.tower.hblowup
      i.succ (C.slices i.succ) x
    let U := U₀ ⊓ U₁
    let ep := (Scheme.Modules.pullbackCongr hap).app (s2c_conormal i₀) ≪≫
      (Scheme.Modules.pullbackId PP).app (s2c_conormal i₀)
    let ef₀ := unionConormalFrameOnSmallerOpen _ U₀ U inf_le_left k e₀
    let ef₁ := unionConormalFrameOnSmallerOpen _ U₁ U inf_le_right k e₁
    exact ⟨U, ⟨hx₀, hx₁⟩, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso ep ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback U.ι).app _ ≪≫ ef₀⟩,
      ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app _ ≪≫ ef₁⟩⟩
  haveI : Mono (comparisonMap i₀ i₁ σ (𝟙 PP)
      ((Category.id_comp i₀).trans hc.symm)) := by
    apply (unionConormal_comparison_mono_iff i₀ i₁ σ (𝟙 PP)
      ((Category.id_comp i₀).trans hc.symm)).mpr
    have hq : (a ≫ p) ≫ i₀ = i₁ ≫ σ := by
      simpa only [Category.id_comp] using hcc
    have hmI : Mono ((Scheme.Modules.pullback i₁).map
        (idealPullbackMap i₀ i₁ σ (a ≫ p) hq)) := by
      exact (unionConormal_comparison_mono_iff i₀ i₁ σ (a ≫ p) hq).mp
        (unionConormal_comparison_mono_congr i₀ i₁ (Category.id_comp σ)
          (a ≫ p) hcc hq hm)
    rw [← idealPullbackMap_eq_of_ambient i₀ i₁ σ (a ≫ p) (𝟙 PP) hq
      ((Category.id_comp i₀).trans hc.symm)]
    exact hmI
  let e := s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))
  let f₀ := ((Scheme.Modules.pullbackId PP).app (s2c_conormal i₀)).inv ≫
    comparisonMap i₀ i₁ σ (𝟙 PP) ((Category.id_comp i₀).trans hc.symm)
  haveI : Mono f₀ := by dsimp only [f₀]; infer_instance
  letI := unionConormal_restrict_preservesFiniteLimits e.hom
  haveI : Mono ((Scheme.Modules.restrictFunctor e.hom).map f₀) :=
    preserves_mono_of_preservesLimit _ _
  exact unionConormal_mono_map_of_natIso
    (Scheme.Modules.restrictFunctorIsoPullback e.hom) f₀

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_route_n_comparison_mono_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 < R.r) :
    Mono (supplierC3StageComparison C i) := by
  obtain ⟨p, sq, hcomp⟩ := supplier_c3_route_n_total_ideal_comparison_aux R C i
  exact supplier_c3_route_n_comparison_mono_of_total_ideal_aux R C i p sq hcomp

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_route_n_step_aux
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
        Nonempty (E.X₃ ≅ pairedC3HyperplaneQuotient k (C.residue.indices i)) := by
  letI : Mono (supplierC3StageComparison C i) :=
    supplier_c3_route_n_comparison_mono_aux R C i hi
  obtain ⟨e⟩ := supplier_c3_route_n_hyperplane_cokernel_aux R C i hi
  exact supplier_c3_route_n_step_of_cokernel_aux R C i e

end HodgeLean.Foundations.Program.SchoenC3Tower
