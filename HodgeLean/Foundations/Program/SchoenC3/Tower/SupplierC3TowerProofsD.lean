module

public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerProofsC
public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerProofsE
public import HodgeLean.Foundations.Program.G32Native.PairedC3RulingIdealTransport

/-!
# C3 tower steps at a supplier tower (proofs, part 2 of 2, file D of A-E)

Split of `SupplierC3TowerProofs` by dependency order: selected last blow-up and numerical steps (bodies 31-40).
`supplier_c3_numerical_of_normalized_residual_aux` and its 14 imports (the B1/B3 stack) are in `SupplierC3TowerProofsE`,
imported here, to keep each build under 8 GB. The ruling-input targets once here are in `SupplierC3TowerRulingProofs`
(bodies unchanged). The public statements are in `SupplierC3Tower`; `SupplierC3TowerProofs` re-exports files A-E
(through D and E).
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
theorem supplierC3_selected_last_total_transform_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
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
  apply G32Native.paired_c3_global_union (C.slices i.castSucc).left (R.tower.b i).left
    (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩)
    _ (fun _ => Iff.rfl) e he
  intro y hs hk
  obtain ⟨V, hy, hV⟩ := supplier_c3_selected_residual_union_neighborhood_aux R C i hi y hs hk
  refine ⟨V, hy, ?_⟩
  rwa [← C.sliceStrict i]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_selected_final_geometry_aux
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
            1 (1 : ℂ)).left g.left := by
  have hs : i.succ = Fin.last R.r := Fin.ext hi
  have frames := supplier_c3_selected_total_transform_frames_aux R C i hi
  have identity := supplierC3_selected_last_total_transform_aux R C i hi
  have ruling := supplierC3_selected_marked_ruling_aux R C i hi
  have restriction := supplierC3_selected_residual_restriction_aux R W eWr C i
  have hn := supplier_c3_route_n_component_noncontainment_aux R C i
  have hdata : ∃ σ : (R.tower.B i.succ).left ⟶ (R.tower.B i.castSucc).left,
      let I := (C.slices i.castSucc).left.ker.comap σ
      let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
      let M := K.comap σ ⊔ I
      I = (C.slices i.succ).left.ker ⊓ M ∧
      (∀ x : I.subscheme, ∃ U : I.subscheme.Opens,
        x ∈ U ∧ IsAffine U.toScheme ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj (s2c_conormal I.subschemeι) ≅
          (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin k) :
            U.toScheme.Modules))) ∧
      (¬ Set.range (C.slices i.succ).left ⊆ (M.support : Set _)) ∧
      M.comap (C.slices i.succ).left =
        s2e_s2b_residueIdeal k (C.residue.indices i) ∧
      ∃ g : G32Native.residualComponent (V := R.tower.B i.succ) M ⟶
          AlgebraicGeometry.RamifiedNormalization.StageFour.projectiveLine,
        Smooth g.left ∧ CategoryTheory.IsPullback
          (G32Native.residualIntersection (C.slices i.succ) M).hom
          (G32Native.residualIntersectionSecond (C.slices i.succ) M).left
          (AlgebraicGeometry.RamifiedNormalization.StageFour.projectiveLineChart
            1 (1 : ℂ)).left g.left := by
    refine ⟨(R.tower.b i).left, identity, frames, hn, restriction, ?_⟩
    exact G32Native.paired_ruling_of_ideal_eq (C.slices i.succ) _ _
      (Scheme.IdealSheafData.comap_sup _ _ _) _ ruling
  rw [hs, C.sliceLast] at hdata
  exact hdata

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_selected_final_union_geometry_aux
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
            1 (1 : ℂ)).left g.left := by
  obtain ⟨σ, hI, hframes, hn, hJ, g, hsm, sq₂⟩ :=
    supplier_c3_selected_final_geometry_aux R C i hi
  dsimp only at hI hframes hn hJ
  let I := (C.slices i.castSucc).left.ker.comap σ
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let M := K.comap σ ⊔ I
  letI := C.sliceImmersion i.castSucc
  obtain ⟨p, sq⟩ := G32Native.paired_last_total_transform_pullback C.ℓ M
    (C.slices i.castSucc).left σ hI
  refine ⟨σ, p, sq, ?_, ?_, hJ, g, hsm, sq₂⟩
  · rw [hI] at hframes
    exact hframes
  · intro hsub
    exact hn (C.ℓ.left.range_subset_ker_support.trans hsub)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_numerical_of_normalized_last_blowup_aux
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
      degree (s2e_normalEuler C.ι k c) ≠ 0 := by
  letI := C.residue.curve
  let γ : g3_power R.Z (2 * k) ⟶ R.B₀ :=
    eqToHom (congrArg (g3_power R.Z) hdegree.symm) ≫ R.«γ»
  letI : IsFinite γ.left := by
    dsimp only [γ, Over.comp_left]
    infer_instance
  have hsurj : Function.Surjective (Point.map γ) := by
    obtain ⟨_, hs, _⟩ := s2e_symmetric_quotient_reindex R.Z R.B₀
      (h + 1) (2 * k) hdegree.symm R.«γ» R.gamma_invariant R.gamma_surjective
      R.gamma_universal
    exact hs
  have hframes := G32Native.paired_retained_slice_conormal_frames
    R.Z R.B₀ k R.r γ hsurj R.tower.B R.tower.e₀ R.tower.b R.tower.D
      R.tower.hcartier R.tower.hblowup (Fin.last R.r) C.ℓ
  exact supplier_c3_numerical_of_normalized_residual_aux R C c hc I n hI
    (G32Native.pairedLastBlowupPresentation C.ℓ k _ _ Jres hnot
      i₀ σ p sq e₀ C₁ c₀ g sq₂ e he hframes)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_numerical_of_retained_last_blowup_aux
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
      degree (s2e_normalEuler C.ι k c) ≠ 0 := by
  obtain ⟨e, he⟩ := (G32Native.residual_intersection_subscheme_iff
    C.ℓ Jres (s2e_s2b_residueIdeal k j)).mpr hJ
  exact supplier_c3_numerical_of_normalized_last_blowup_aux R C c hc
    Jres hnot i₀ σ p sq e₀ C₁ c₀ g sq₂
    (s2e_s2b_residueIdeal k j)
    (s2e_linearProjectiveOverIso (G32Native.pairedC3CoordinateSwap k j)).symm
    (G32Native.pairedC3_coordinate_swap_inverse_hyperplane k j) e he

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_numerical_of_retained_lci_frames_aux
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
      degree (s2e_normalEuler C.ι k c) ≠ 0 := by
  haveI := G32Native.paired_last_lci_comparison_of_frames i₀
    (G32Native.residualUnionι C.ℓ Jres).left σ p sq k e₀ hT
  exact supplier_c3_numerical_of_retained_last_blowup_aux R C c hc Jres hnot
    i₀ σ p sq e₀ C₁ c₀ g sq₂ j hJ

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_numerical_of_c3_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    [IsIntegral W.left] [IsProjective W.hom]
    (c : letI := C.hQ; s2e_supportedClass W (s2e_componentCycle C.ι ℚ) k)
    (hc : letI := C.hQ; a3b4_IsCycleClass W.hom (s2e_componentCycle C.ι ℚ) k c)
    (hr : 0 < R.r) :
    ∃ degree : Cohomology ℚ (TopCat.of (ComplexPoint C.Q)) (2 * k) →ₗ[ℚ] ℚ,
      degree (s2e_normalEuler C.ι k c) ≠ 0 := by
  let i : Fin R.r := ⟨R.r - 1, by omega⟩
  have hi : i.val + 1 = R.r := by dsimp [i]; omega
  obtain ⟨e₀⟩ := supplier_c3_penultimate_frame_witness_aux R C i hi
  obtain ⟨σ, p, sq, hframes, hn, restriction, g, hsm, sq₂⟩ :=
    supplier_c3_selected_final_union_geometry_aux R C i hi
  let I := (C.slices i.castSucc).left.ker.comap σ
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let M := K.comap σ ⊔ I
  letI := C.sliceImmersion i.castSucc
  obtain ⟨C₁, hdimC, c₀, hc₀, g', hsm', sq₂'⟩ :=
    G32Native.paired_ruling_point_witness C.ℓ M g hsm sq₂
  letI := hdimC
  letI := hc₀
  letI := hsm'
  exact supplier_c3_numerical_of_retained_lci_frames_aux R C c hc M hn
    (C.slices i.castSucc).left σ p sq hframes e₀ C₁ c₀ g' sq₂'
    (C.residue.indices i) restriction

end HodgeLean.Foundations.Program.SchoenC3Tower
