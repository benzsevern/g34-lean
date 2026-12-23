module

public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerProofsE1
public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerProofsE2
public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerProofsE3
public import HodgeLean.Foundations.Program.SchoenCycleC2TowerDimensionHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2ProjectiveCoheightHelpers
public import HodgeLean.Foundations.Program.G32Native.PairedConormalProjectiveNumerical
public import HodgeLean.Foundations.Program.G32Native.PairedResidualConormalSequence
public import HodgeLean.Foundations.Program.G32Native.EtaleLocusConormal
public import HodgeLean.Foundations.Program.G32Native.OpenConormalTransport
public import HodgeLean.Foundations.Program.G32Native.PairedResidualHyperplaneIsoSequence
public import HodgeLean.Foundations.Program.G32Native.PrimitiveNonzero.HyperplaneClass
public import HodgeLean.Foundations.Program.G32Native.ComponentInstances
public import HodgeLean.Adapters.IntersectionProductScafPart01

/-!
# C3 tower steps at a supplier tower (proofs, part 2 of 2, file E)

`supplier_c3_numerical_of_normalized_residual_aux`, moved from `SupplierC3TowerProofsD` with its body unchanged,
together with exactly the imports its statement and body use (the B1/B3 numerical stack), so that the module holding it
builds alone under the memory cap. The three heaviest steps (the normal-field input and the two cover applications) are
lemmas in `SupplierC3TowerProofsE1` to `E3`, which this module imports. `SupplierC3TowerProofsD` imports this module
(its next numerical step reads this one) and `SupplierC3TowerProofs` re-exports it. The public statement is in
`SupplierC3Tower`.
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
theorem supplier_c3_numerical_of_normalized_residual_aux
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
      degree (s2e_normalEuler C.ι k c) ≠ 0 := by
  classical
  let : ChartedSpace ℂ (rsq_Quot S.χ.ker D.C) := R.chartY
  let : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker D.C) := R.manifoldY
  letI : IsClosedImmersion C.ℓ.left := C.slice_immersion
  letI : IsClosedImmersion C.ι.left := C.component_immersion
  have hcover := supplier_c3_normalized_residual_cover_finite_type R eWr
  obtain ⟨hft, hqc, hsep⟩ := hcover
  have hnear := supplier_c3_normalized_residual_etale_near_slice R C
  obtain ⟨U, hU, hEt⟩ := hnear
  have hdim0 := s2e_retained_tower_dimension R.Z R.B₀ R.dimZ (h + 1) R.r R.«γ» R.gamma_surjective
    R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hcartier R.tower.hblowup (Fin.last R.r)
  have hdim : TopologicalSpace.dim (R.tower.B (Fin.last R.r)).left = 2 * k := hdim0.trans hdegree
  letI := hft
  letI := hqc
  letI := hsep
  let β := eWr.inv ≫ s2b_normalizationMap (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r))
  have he : Etale (β.left ∣_ U) := hEt
  have hproj : C.ι ≫ β = C.eQ.hom ≫ C.ℓ := C.square
  have hrange : Set.range (C.ι ≫ β).left ⊆ U := by
    rw [hproj]
    rintro _ ⟨x, rfl⟩
    exact hU ⟨C.eQ.hom.left x, rfl⟩
  have hQinst := g32n_componentInstances k C.Q C.eQ
  obtain ⟨_, hQs, hQp⟩ := hQinst
  letI := hQs
  letI := hQp
  letI : SmoothOfRelativeDimension k C.Q.hom := by
    have hq := (inferInstance : SmoothOfRelativeDimension
      (TopologicalSpace.dim C.Q.left) C.Q.hom)
    rw [s2e_projective_model_dimension C.Q k C.eQ] at hq
    exact hq
  letI : SmoothOfRelativeDimension (k + k) (R.tower.B (Fin.last R.r)).hom := by
    have hb := (inferInstance : SmoothOfRelativeDimension
      (TopologicalSpace.dim (R.tower.B (Fin.last R.r)).left) (R.tower.B (Fin.last R.r)).hom)
    rw [hdim, two_mul] at hb
    exact hb
  let V := β.left ⁻¹ᵁ U
  let j := IsOpenImmersion.lift V.ι C.ι.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hrange ⟨x, rfl⟩)
  have hj : j ≫ V.ι = C.ι.left := IsOpenImmersion.lift_fac _ _ _
  letI : IsClosedImmersion (j ≫ V.ι) := hj.symm ▸ C.component_immersion
  letI : IsClosedImmersion j := IsClosedImmersion.of_comp j V.ι
  letI : SmoothOfRelativeDimension (k + k)
      (U.ι ≫ (R.tower.B (Fin.last R.r)).hom) := by
    simpa only [Nat.zero_add] using smoothOfRelativeDimension_comp
      0 (k + k) U.ι (R.tower.B (Fin.last R.r)).hom
  letI := he
  letI : SmoothOfRelativeDimension (k + k) (V.ι ≫ W.hom) := by
    have hsm := smoothOfRelativeDimension_comp 0 (k + k)
      (β.left ∣_ U) (U.ι ≫ (R.tower.B (Fin.last R.r)).hom)
    simpa only [Nat.zero_add, morphismRestrict_ι_assoc, Over.w β] using hsm
  let PP : Over (Spec ↧ℂ) := Over.mk
    (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))
  letI : IsIntegral PP.left := HodgeLean.Adapters.IntersectionProductScaf_projective_integral k
  letI : Smooth PP.hom := HodgeLean.Adapters.IntersectionProductScaf_projective_smooth k
  have hseq0 := G32Native.paired_residual_conormal_sequence C.ℓ k _ F
  obtain ⟨f, g, hfg, hseq⟩ := hseq0
  have hEβ := G32Native.s2e_i1_etale_locus_component_conormalIso
    C.ℓ β U hU he C.eQ.hom C.ι hproj.symm
  obtain ⟨Eβ⟩ := hEβ
  have hEv := G32Native.i1_openConormalIso_aux C.ι V.ι j hj
  obtain ⟨Ev⟩ := hEv
  have hM := G32Native.residual_hyperplane_sequence_transport_iso k n I hI
      (s2c_conormal C.ℓ.left) f g hfg hseq
  obtain ⟨M, EM, f', g', hz, hseq'⟩ := hM
  let eQ' := C.eQ ≪≫ n.symm
  let EN : s2c_conormal j ≅ (Scheme.Modules.pullback eQ'.hom.left).obj M :=
    Ev ≪≫ Eβ ≪≫ (Scheme.Modules.pullback C.eQ.hom.left).mapIso EM ≪≫
      (Scheme.Modules.pullbackComp C.eQ.hom.left n.inv.left).app M
  have hk : 0 < k := by omega
  have hHc := G32Native.PrimitiveNonzero.hyperplane_class C.Q k hk eQ'
  obtain ⟨hH, cH, hcH⟩ := hHc
  exact G32Native.paired_conormal_projective_numerical
    @supplier_c3_normalized_residual_normal_field
    C.ι k c hc V V.ι j hj hk eQ' hH cH hcH M EN f' g' hz hseq'

end HodgeLean.Foundations.Program.SchoenC3Tower
