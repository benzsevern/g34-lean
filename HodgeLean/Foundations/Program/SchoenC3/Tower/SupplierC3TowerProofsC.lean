module

public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerProofsB

/-!
# C3 tower steps at a supplier tower (proofs, part 2 of 2, file C of A-E)

Split of `SupplierC3TowerProofs` by dependency order: Route N stage, penultimate frames, selected centre charts
(bodies 21-30). The ruling-input targets once here are in `SupplierC3TowerRulingProofs` (bodies unchanged). The
public statements are in `SupplierC3Tower`; `SupplierC3TowerProofs` re-exports files A-E (through D and E).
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
theorem supplier_c3_route_n_stage_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (n : ℕ) (hn : n < R.r) :
    Nonempty (supplierC3StageConormal C ⟨n, by omega⟩ ≅
      pairedC3SplitBundle k (k + 1 - R.r + n) (R.r - 1 - n)) := by
  have hrk : R.r ≤ k + 1 := by
    have hc := Fintype.card_le_of_injective _ C.residue.indices.injective
    simpa only [Fintype.card_fin] using hc
  induction n with
  | zero =>
    have hz : (⟨0, by omega⟩ : Fin (R.r + 1)) = 0 := by
      apply Fin.ext
      simp only [Fin.val_zero]
    rw [hz]
    simpa only [Nat.add_zero, Nat.sub_zero] using
      supplier_c3_route_n_initial_aux R C (by omega)
  | succ n ih =>
    let i : Fin R.r := ⟨n, by omega⟩
    obtain ⟨en⟩ := ih (by omega)
    obtain ⟨E, hE, hqc, hframes, e₁, e₂, _, ⟨e₃⟩⟩ :=
      supplier_c3_route_n_step_aux R C i (by dsimp [i]; omega)
    have he₁ : E.X₁ ≅ pairedC3SplitBundle k
        (k + 1 - R.r + n) ((R.r - 1 - (n + 1)) + 1) := by
      have hb : R.r - 1 - n = (R.r - 1 - (n + 1)) + 1 := by omega
      exact e₁ ≪≫ en ≪≫ eqToIso (congrArg
        (pairedC3SplitBundle k (k + 1 - R.r + n)) hb)
    obtain ⟨es⟩ := paired_c3_route_n_splitting_aux k
      (k + 1 - R.r + n) (R.r - 1 - (n + 1)) (by omega) (by omega)
      (C.residue.indices i) E hE hqc hframes he₁ e₃
    have ha : k + 1 - R.r + n + 1 = k + 1 - R.r + (n + 1) := by omega
    exact ⟨e₂.symm ≪≫ es ≪≫ eqToIso (congrArg
      (fun a => pairedC3SplitBundle k a (R.r - 1 - (n + 1))) ha)⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_route_n_penultimate_frame_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (last : Fin R.r) (hlast : last.val + 1 = R.r) :
    Nonempty (supplierC3StageConormal C last.castSucc ≅
      (SheafOfModules.free (Fin k) : (pairedC3Proj k).Modules)) := by
  have hrk : R.r ≤ k + 1 := by
    have hc := Fintype.card_le_of_injective _ C.residue.indices.injective
    simpa only [Fintype.card_fin] using hc
  have hzero : R.r - 1 - last.val = 0 := by omega
  have hrank : k + 1 - R.r + last.val = k := by omega
  have hindex : (⟨last.val, by omega⟩ : Fin (R.r + 1)) = last.castSucc :=
    Fin.ext rfl
  have hs := supplier_c3_route_n_stage_aux R C last.val last.isLt
  rw [hindex, hzero, hrank] at hs
  exact hs

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_penultimate_extension_aux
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
      Nonempty (E.X₃ ≅ SheafOfModules.free (Fin (R.r - 1))) := by
  obtain ⟨e⟩ := supplier_c3_route_n_penultimate_frame_aux R C last hlast
  have hrk : R.r ≤ k + 1 := by
    have hc := Fintype.card_le_of_injective _ C.residue.indices.injective
    simpa only [Fintype.card_fin] using hc
  have hdim : (k + 1 - R.r) + (R.r - 1) = k := by
    have := last.isLt
    omega
  exact paired_c3_extension_of_frame _ _ _ _ hdim e

theorem supplier_c3_penultimate_frame_witness_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (last : Fin R.r) (hlast : last.val + 1 = R.r) :
    Nonempty (s2c_conormal (C.slices last.castSucc).left ≅
      (SheafOfModules.free (R :=
        (ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)).ringCatSheaf)
        (Fin k) :
        (ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)).Modules)) := by
  have hx := supplier_c3_penultimate_extension_aux R C last hlast
  let E := Classical.choose hx
  have hE := Classical.choose_spec hx
  letI : E.X₂.IsQuasicoherent := hE.2.1
  let eM := Classical.choice hE.2.2.1
  let e₁ := Classical.choice hE.2.2.2.1
  let e₃ := Classical.choice hE.2.2.2.2
  letI : E.X₃.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso e₃.symm inferInstance
  have hr := last.isLt
  have hrk : R.r ≤ k + 1 := by
    have hc := Fintype.card_le_of_injective _ C.residue.indices.injective
    simpa only [Fintype.card_fin] using hc
  have hdim : (k + 1 - R.r) + (R.r - 1) = k := by omega
  let e := s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))
  let F := Scheme.Modules.pullback e.hom
  letI : F.IsEquivalence := paired_module_pullback_isEquivalence e
  letI : (SheafOfModules.pushforward e.hom.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward e.hom).IsRightAdjoint
  let frame := pairedC3FreeExtensionFrame ℂ k E hE.1 _ _ e₁ e₃
  let reindex := (SheafOfModules.freeFunctor (R :=
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ)).ringCatSheaf)).mapIso
      (Equiv.cast (congrArg Fin hdim)).toIso
  exact ⟨F.preimageIso (eM.symm ≪≫ frame ≪≫ reindex ≪≫
    (SheafOfModules.pullbackObjFreeIso e.hom.toRingCatSheafHom (Fin k)).symm)⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_selected_centre_frame_charts_aux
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
          ((I.comap j).ideal ⟨⊤, isAffineOpen_top _⟩) = Ideal.span (Set.range f) := by
  dsimp only
  obtain ⟨d, n, hn, U, u, v, a, hxU, hu, hv, F, e, hF, hI, hvc, hdc⟩ :=
    supplier_c3_selected_last_adapted_coordinates_aux R C i hi x hx
  letI := HodgeLean.Foundations.Program.s2e_step1_sectionAlgebra (R.tower.B i.castSucc) U.1
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  have hK : K.ideal U = Ideal.span
      {F (MvPolynomial.X (e ⟨1, by omega⟩)), F (MvPolynomial.X (e 0))} := by
    change (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal U ⊔
      (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = _
    rw [hu, hv, ← Ideal.span_union, Set.singleton_union,
      ← Ideal.span_pair_sub_mul_right u v a, hdc, hvc]
    rfl
  refine ⟨U.1, hxU, ?_⟩
  intro y hy _
  have H := G32Native.paired_c3_coordinate_blowup_regular_charts
    (R.tower.B i.castSucc) (R.tower.B i.succ) (R.tower.b i) K
    (C.slices i.castSucc).left.ker (R.tower.hcartier i) (R.tower.hblowup i)
    U F.toRingHom hF (n + 1) (by omega) e hK hI y hy
  obtain ⟨A, j, hj, hyj, f, hreg, hgen⟩ := H
  refine ⟨A, j, hj, hyj, (fun t => f (Fin.cast hn.symm t)), ?_, ?_⟩
  · rw [← List.ofFn_congr hn f]
    exact hreg
  · rw [hgen]
    congr 1
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Fin.cast hn t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Fin.cast hn.symm t, rfl⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_selected_centre_frame_chart_at_point_aux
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
          ((I.comap j).ideal ⟨⊤, isAffineOpen_top _⟩) = Ideal.span (Set.range f) := by
  dsimp only
  let PP : Over (Spec ↧ℂ) := Over.mk
    (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))
  letI : IsProjective PP.hom := s0_projective_space_projective _ _
  letI : JacobsonSpace (ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)) :=
    LocallyOfFiniteType.jacobsonSpace PP.hom
  let σ := (R.tower.b i).left
  let I := (C.slices i.castSucc).left.ker.comap σ
  let 𝒜 : Set (R.tower.B i.castSucc).left.Opens := {U |
    ∀ y : (R.tower.B i.succ).left, σ y ∈ U →
      σ y ∈ (C.slices i.castSucc).left.ker.support →
      ∃ (A : CommRingCat.{0}) (j : Spec A ⟶ (R.tower.B i.succ).left)
      (_ : IsOpenImmersion j), y ∈ j.opensRange ∧
      ∃ f : Fin k → A, RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f) ∧
        Ideal.map (Scheme.ΓSpecIso A).hom.hom
          ((I.comap j).ideal ⟨⊤, isAffineOpen_top _⟩) = Ideal.span (Set.range f)}
  let O : (ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)).Opens :=
    ⨆ U : 𝒜, (C.slices i.castSucc).left ⁻¹ᵁ U.val
  have hcov : ((s2e_s2b_residueIdeal k (C.residue.indices i)).support :
      Set (ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ))) ⊆ (O : Set _) := by
    apply G32Native.paired_c3_closed_point_cover
      (s2e_s2b_residueIdeal k (C.residue.indices i)).support.isClosed O.isOpen
    intro z hz hclosed
    let p : ComplexPoint PP := Over.homMk (pointOfClosedPoint PP.hom z hclosed)
      (pointOfClosedPoint_comp PP.hom z hclosed)
    have hp : p.underlying = z := pointOfClosedPoint_apply PP.hom z hclosed _
    obtain ⟨U, hpU, hU⟩ :=
      supplier_c3_selected_centre_frame_charts_aux R C i hi p (by rwa [hp])
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨⟨U, hU⟩, ?_⟩
    change (C.slices i.castSucc).left z ∈ U
    simpa only [hp] using hpU
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov hx)
  exact ⟨U.val, hxU, U.property⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_selected_off_centre_frame_chart_aux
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
          ((I.comap j).ideal ⟨⊤, isAffineOpen_top _⟩) = Ideal.span (Set.range f) := by
  dsimp only
  let σ := (R.tower.b i).left
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let U : (R.tower.B i.castSucc).left.Opens :=
    ⟨(K.support : Set _)ᶜ, K.support.isClosed.isOpen_compl⟩
  let V := σ ⁻¹ᵁ U
  obtain ⟨e, he, _⟩ := supplier_c3_selected_off_centre_iso_aux R C i
  have hfac : e.hom ≫ U.ι = V.ι ≫ σ := by
    rw [he]
    exact morphismRestrict_ι σ U
  let g := e.hom ≫ U.ι
  letI : IsOpenImmersion g := by dsimp only [g]; infer_instance
  let I := (C.slices i.castSucc).left.ker
  letI : SmoothOfRelativeDimension (k + k) (R.tower.B i.castSucc).hom := by
    simpa only [two_mul] using supplier_c3_selected_ambient_relative_dimension_aux R C i.castSucc
  letI : SmoothOfRelativeDimension k (I.subschemeι ≫ (R.tower.B i.castSucc).hom) :=
    supplier_c3_selected_slice_image_dimension_aux R C i.castSucc
  let z : V.toScheme := ⟨y, hcentre⟩
  have hz : g z ∈ I.support := by
    have hzf := congrArg (fun f : V.toScheme ⟶ (R.tower.B i.castSucc).left => f z) hfac
    change g z = σ y at hzf
    rw [hzf]
    exact hslice
  obtain ⟨A, j, hj, hzj, f, hreg, hI⟩ :=
    G32Native.paired_c3_open_regular_chart (R.tower.B i.castSucc).hom g I
      k k z hz
  letI := hj
  refine ⟨A, j ≫ V.ι, inferInstance, ?_, f, hreg, ?_⟩
  · obtain ⟨w, hw⟩ := hzj
    exact ⟨w, congrArg (fun t : V.toScheme => V.ι t) hw⟩
  · have heq : ((I.comap σ).comap (j ≫ V.ι)) = (I.comap g).comap j := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Category.assoc, ← hfac]
    change Ideal.map (Scheme.ΓSpecIso A).hom.hom
      (((I.comap σ).comap (j ≫ V.ι)).ideal ⟨⊤, isAffineOpen_top _⟩) = _
    rw [heq]
    exact hI

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem supplier_c3_selected_total_transform_frames_aux
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    let I := (C.slices i.castSucc).left.ker.comap (R.tower.b i).left
    ∀ x : I.subscheme, ∃ (U : I.subscheme.Opens), x ∈ U ∧ IsAffine U.toScheme ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj (s2c_conormal I.subschemeι) ≅
        (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin k) : U.toScheme.Modules)) := by
  dsimp only
  let I := (C.slices i.castSucc).left.ker.comap (R.tower.b i).left
  let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
  letI := C.sliceImmersion i.castSucc
  apply G32Native.paired_c3_local_frames_of_regular_charts I k
  intro z
  let y := I.subschemeι z
  have hyI : y ∈ I.support := by
    change y ∈ (I.support : Set (R.tower.B i.succ).left)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  have hs : (R.tower.b i).left y ∈ (C.slices i.castSucc).left.ker.support := by
    have hy := hyI
    change y ∈ (((C.slices i.castSucc).left.ker.comap (R.tower.b i).left).support :
      Set _) at hy
    rw [Scheme.IdealSheafData.support_comap] at hy
    exact hy
  by_cases hk : (R.tower.b i).left y ∈ K.support
  · have hrange : (R.tower.b i).left y ∈ Set.range (C.slices i.castSucc).left := by
      change (R.tower.b i).left y ∈ ((C.slices i.castSucc).left.ker.support : Set _) at hs
      rw [Scheme.Hom.support_ker,
        (C.slices i.castSucc).left.isClosedEmbedding.isClosed_range.closure_eq] at hs
      exact hs
    obtain ⟨x, hx⟩ := hrange
    have hp := supplier_c3_selected_unprocessed_restrictions_aux R C i.castSucc i le_rfl
    have hKres : K.comap (C.slices i.castSucc).left =
        s2e_s2b_residueIdeal k (C.residue.indices i) := by
      dsimp only [K]
      rw [Scheme.IdealSheafData.comap_sup, hp.1, hp.2, sup_idem]
    have hxH : x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support := by
      change x ∈ ((s2e_s2b_residueIdeal k (C.residue.indices i)).support :
        Set (ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)))
      rw [← hKres, Scheme.IdealSheafData.support_comap]
      change (C.slices i.castSucc).left x ∈ K.support
      rwa [hx]
    obtain ⟨U, hxU, hU⟩ :=
      supplier_c3_selected_centre_frame_chart_at_point_aux R C i hi x hxH
    exact hU y (by rwa [hx] at hxU) hs
  · exact supplier_c3_selected_off_centre_frame_chart_aux R C i hi y hs hk

end HodgeLean.Foundations.Program.SchoenC3Tower
