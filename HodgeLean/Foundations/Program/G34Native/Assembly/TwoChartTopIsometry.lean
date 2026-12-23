module

public import HodgeLean.Foundations.Program.G34Native.Assembly.TwoChartTopScalar
public import HodgeLean.Foundations.Program.G34Native.Assembly.TwoChartTopIsotropy
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodMarkings
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodPolarized
public import HodgeLean.Foundations.Program.UniversalFamilyB60bTransport

/-! # FM-0.2 at Top's binders, model half

At the binders of `g34_actual_theoremA_of_premises`, and the facts behind the inconsistency of the
BEFORE Φ binders.

* `G34TwoChart.baseChange_bilin_of_isometry`, `G34TwoChart.sigmaQ_baseChange`,
  `G34TwoChart.b2_conj_smul`: scalar extension of an isometry; a rational map commutes with
  complex conjugation; `b2_conj` is conjugate-linear.
* `seed_mark_isometry` (link (c)): `hpol` makes each `mark t` an isometry of the polarization
  forms `E_ω` (through `b60b_dualForm_map_equiv`).
* `top_transported_eq_model_isometric` (links (a)–(c)): the rational identification
  `ρ = τ ∘ compare⁻¹ ∘ mark` of step (a) is an isometry from the seed's `E_ω` to `Q ref`.
* `top_Psi_isometry` (link (d), through `weil_period_marking_form`) and `top_Psi_conj`:
  `Q_ℂ (Ψ_ρ x) (Ψ_ρ y) = E_ℂ x y` with `E = weil_period_E (weil_period_diag 3 1)` (so `κ = 1`),
  and `Ψ_ρ` commutes with conjugation.
* `top_phi_binders_scalar_isometric`: `top_phi_binders_scalar_member` with `ρ` isometric
  (the Baire step runs over the countable type of isometric `ρ`).
* The inconsistency itself (BEFORE `hperiod_compat_vhs` and `filtration_eq` on one `period`, with
  full rank of `d period`) is `G34PlaneAmendmentJointWitness.phi_frame_model_clash`. The former
  `top_phi_binders_inconsistent` (rank taken from `g34_retained_periodMap_rank`) and
  `top_binders_inconsistent` (Top's telescope) were retired by the Top amendment: with the rank as a
  hypothesis they had the content of `phi_frame_model_clash`, and the amended `_rank` no longer
  takes the BEFORE binders. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program.G34Native

open MarkedReferencePrymEndpoint (boundaryAnchor index marked_reference_prym_based_match)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

namespace G34TwoChart

/-- Scalar extension of an isometry: if `B' (f x) (f y) = B x y`, then the same holds for the
scalar extensions, on all of `A ⊗[R] M`.
Source: `LinearMap.BilinForm.baseChange_tmul`, `LinearMap.baseChange_tmul`. -/
theorem baseChange_bilin_of_isometry {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (B : LinearMap.BilinForm R M) (B' : LinearMap.BilinForm R N) (f : M →ₗ[R] N)
    (hf : ∀ x y, B' (f x) (f y) = B x y) (a b : A ⊗[R] M) :
    B'.baseChange A (f.baseChange A a) (f.baseChange A b) = B.baseChange A a b := by
  induction a using TensorProduct.inductionOn with
  | tmul s u =>
    induction b using TensorProduct.inductionOn with
    | tmul t w =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, hf]
    | add b₁ b₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add a₁ a₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- A rational linear map commutes with the complex conjugation of `ℂ ⊗[ℚ] -`.
Source: `HodgeBlocks.sigmaQ_tmul`. -/
theorem sigmaQ_baseChange {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
    [Module ℚ N] (f : M →ₗ[ℚ] N) (a : ℂ ⊗[ℚ] M) :
    HodgeBlocks.sigmaQ N (f.baseChange ℂ a) = f.baseChange ℂ (HodgeBlocks.sigmaQ M a) := by
  induction a using TensorProduct.inductionOn with
  | tmul s u =>
    change HodgeBlocks.sigmaQR N (f.baseChange ℂ (s ⊗ₜ u)) =
      f.baseChange ℂ (HodgeBlocks.sigmaQR M (s ⊗ₜ u))
    rw [LinearMap.baseChange_tmul, HodgeBlocks.sigmaQ_tmul, HodgeBlocks.sigmaQ_tmul,
      LinearMap.baseChange_tmul]
  | add a₁ a₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- `b2_conj` is conjugate-linear.
Source: `b2_conj` (`rTensor` of complex conjugation). -/
theorem b2_conj_smul (Λ' : Type*) [AddCommGroup Λ'] (μ : ℂ) (a : ℂ ⊗[ℤ] Λ') :
    b2_conj Λ' (μ • a) = (starRingEnd ℂ) μ • b2_conj Λ' a := by
  induction a using TensorProduct.inductionOn with
  | tmul s u =>
    rw [TensorProduct.smul_tmul']
    change (starRingEnd ℂ) (μ • s) ⊗ₜ[ℤ] u = (starRingEnd ℂ) μ • ((starRingEnd ℂ) s ⊗ₜ[ℤ] u)
    rw [TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add a₁ a₂ h₁ h₂ => rw [smul_add, map_add, map_add, h₁, h₂, smul_add]

end G34TwoChart

local notation "Base" => (Fin 17 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "W" => retainedSmoothingW
local notation "V" => (marked_smoothing_domain W : Set Base)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
local notation "H" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
set_option hygiene false in
local notation "hr" => slitPin.radius_eq
set_option hygiene false in
local notation "href" => slitPin.anchor_eq
set_option quotPrecheck false in
local notation "loop(" j ")" => Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (D).reference) j)
set_option quotPrecheck false in
local notation "T(" j ")" => (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap
local notation "root" => hp_embed QuadraticAlgebra.omega
set_option quotPrecheck false in
local notation "E" => (marked_diagonal_operator D).eigenspace root
local notation "c" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
local notation "M(" j ")" => g34b_Mlog hp_embed 1 c j
local notation "Block" => (Fin 4 → ℂ)
namespace G34TwoChartTop

open G34TwoChart

local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "nrm" => weil_period_normalization 3 1

/-- The seed's polarization form `E_ω` (the form of `weil_period_polarized`).
Source: `weil_period_polarized` (WeilPeriod/WeilPeriodPolarized.lean:17), `polarizationForm`
(RealDefs/F1569.lean:94). -/
abbrev seedForm (seed : wtr_Domain 4) : LinearMap.BilinForm ℚ (HQ (retainedSeedFibre seed).X 1) :=
  polarizationForm (torusCohomology_cupProductOf (retainedSeedFibre seed).X)
    (weil_period_polarized 3 1 (by norm_num) seed).nondegenerate

/- `seedForm` unfolds to the polarization form of the seed fibre, with the nondegeneracy proof
of `weil_period_polarized`. -/
example (seed : wtr_Domain 4) (x y : HQ (retainedSeedFibre seed).X 1) :
    seedForm seed x y = polarizationForm (torusCohomology_cupProductOf (retainedSeedFibre seed).X)
      (weil_period_polarized 3 1 (by norm_num) seed).nondegenerate x y := rfl

set_option maxHeartbeats 400000 in
/-- **Link (c).** Under `hpol`, each `mark t` carries the seed's polarization form `E_ω` to the
polarization form of the Prym fibre at `t` (for any nondegeneracy proof of the latter).
Source: `RespectsPolarization`; `b60b_dualForm_map_equiv`, `b60b_dualForm_congr`. -/
theorem seed_mark_isometry (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark) (t : marked_smoothing_domain W)
    (hP : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (retainedPrymFibre t).X)
      (retainedPrymFibre t).pol))
    (x y : HQ (retainedSeedFibre seed).X 1) :
    polarizationForm (torusCohomology_cupProductOf (retainedPrymFibre t).X) hP (mark t x)
        (mark t y) = seedForm seed x y := by
  letI := (torusCohomology_cupProductOf (retainedSeedFibre seed).X).finite
  letI := (torusCohomology_cupProductOf (retainedPrymFibre t).X).finite
  have hmap : IsNondegenerate (exteriorPower.map 2 (mark t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (retainedSeedFibre seed).X)
        (retainedSeedFibre seed).pol)) := by
    rw [hpol t]; exact hP
  show dualForm hP (mark t x) (mark t y) = dualForm _ x y
  rw [b60b_dualForm_congr (hpol t).symm hP hmap]
  exact b60b_dualForm_map_equiv (mark t) _ hmap x y

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Links (a)–(c), with I3.** `top_transported_eq_model`, where the rational identification
`ρ = τ ∘ compare_b⁻¹ ∘ mark_{r b}` is in addition an isometry from the seed's polarization form
to `Q ref`, for any `τ` that preserves the polarization (a flat transport does).
Source: `top_transported_eq_model`; `compare_polarization`; `seed_mark_isometry`. -/
theorem top_transported_eq_model_isometric
    (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period) (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (b' : boundary_punctured 17) (hbb : b' = b)
    (τ : (D).variation.L.fiber b' ≃ₗ[ℚ] (D).variation.L.fiber ref)
    (hτ : ∀ x y, (D).variation.Q ref (τ x) (τ y) = (D).variation.Q b' x y) :
    ∃ ρ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref,
      (∀ x y, (D).variation.Q ref (ρ x) (ρ y) = seedForm seed x y) ∧
      ((D).variation.F 1 b').map (τ.toLinearMap.baseChange ℂ) =
        (weil_period_F (weil_period_normalization 3 1)
            (wtr_toMat 4 (period (fun j ↦ ((D).radius : ℂ) * b.val j)))).map
          (ρ.toLinearMap.baseChange ℂ ∘ₗ
            (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) := by
  subst hbb
  let tb : marked_smoothing_domain W := ⟨fun j ↦ ((D).radius : ℂ) * b'.val j, (D).chart_mem b' hb⟩
  let C := (D).compare b' hb
  refine ⟨(mark tb).trans (C.symm.trans τ), fun x y ↦ ?_, ?_⟩
  · have hc := (D).compare_polarization b' hb (C.symm (mark tb x)) (C.symm (mark tb y))
    dsimp only at hc
    have e₁ : (D).compare b' hb (C.symm (mark tb x)) = mark tb x := C.apply_symm_apply _
    have e₂ : (D).compare b' hb (C.symm (mark tb y)) = mark tb y := C.apply_symm_apply _
    rw [e₁, e₂] at hc
    change (D).variation.Q ref (τ (C.symm (mark tb x))) (τ (C.symm (mark tb y))) = _
    rw [hτ, hc]
    exact seed_mark_isometry seed mark hpol tb _ x y
  have hF := (D).compare_filtration b' hb
  have hM := filtration_eq tb
  have hCC : (C.symm.toLinearMap.baseChange ℂ) ∘ₗ (C.toLinearMap.baseChange ℂ) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, LinearEquiv.symm_comp, LinearMap.baseChange_id]
  have hFb : (D).variation.F 1 b' =
      (((D).variation.F 1 b').map (C.toLinearMap.baseChange ℂ)).map
        (C.symm.toLinearMap.baseChange ℂ) := by
    rw [← Submodule.map_comp, hCC, Submodule.map_id]
  rw [hFb, hF]
  change ((b60c_F (retainedPrymFibre tb)).map (C.symm.toLinearMap.baseChange ℂ)).map
      (τ.toLinearMap.baseChange ℂ) = _
  rw [← hM]
  refine (Submodule.map_comp _ _ _).symm.trans ?_
  refine (Submodule.map_comp _ _ _).symm.trans ?_
  have hbc : ((mark tb).trans (C.symm.trans τ)).toLinearMap.baseChange ℂ =
      τ.toLinearMap.baseChange ℂ ∘ₗ
        (C.symm.toLinearMap.baseChange ℂ ∘ₗ (mark tb).toLinearMap.baseChange ℂ) := by
    show (τ.toLinearMap ∘ₗ (C.symm.toLinearMap ∘ₗ (mark tb).toLinearMap)).baseChange ℂ = _
    rw [LinearMap.baseChange_comp]
    exact congrArg (τ.toLinearMap.baseChange ℂ ∘ₗ ·) (LinearMap.baseChange_comp _ _)
  congr 1
  refine Eq.trans ?_ (congrArg (fun f ↦ f ∘ₗ
    (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) hbc).symm
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Step (a) with an isometric `ρ`.** `top_frame_le_model`, where `ρ` is in addition an
isometry from the seed's polarization form to `Q ref` (under `hpol`).
Source: `top_frame_graph_le_lifted`, `top_transported_eq_model_isometric`,
`d1_PolarizedVHS.flat`, `slit_radius_eq_one`. -/
theorem top_frame_le_model_isometric
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period) (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (u : Base) (hu : u ∈ V)
    (hb : (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hvhs : (LinearMap.range (G34RetainedPeriodPin.frame period 1 c u).toLinearMap).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E) :
    ∃ ρ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref,
      (∀ x y, (D).variation.Q ref (ρ x) (ρ y) = seedForm seed x y) ∧
      (Matrix.toLin' (wtr_toMat 4 (period u))).graph.map
          (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) ≤
        (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (period u))).map
          (ρ.toLinearMap.baseChange ℂ ∘ₗ
            (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) := by
  have hle := top_frame_graph_le_lifted slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension period u hb hvhs
  have hbre : ∀ j, 0 < ((⟨_, hb⟩ : boundary_punctured 17).val j).re :=
    fun j ↦ slit_scaled_re_pos slitPin hu j
  obtain ⟨ρ, hiso, hρ⟩ := top_transported_eq_model_isometric slitPin seed mark hpol period
    filtration_eq ⟨_, hb⟩ hbre
    (boundary_cover 17 (boundary_principalLift ⟨_, hb⟩))
    (boundary_cover_principalLift _)
    ((D).variation.L.transport (Path.Homotopic.Quotient.mk
      ((PathConnectedSpace.somePath (boundary_principalLift ⟨_, hb⟩) (fun _ ↦ (D).reference)).map
        (boundary_cover 17).continuous)))
    (fun x y ↦ (D).variation.flat _ _ _ x y)
  have hu' : (fun j ↦ ((D).radius : ℂ) * (⟨_, hb⟩ : boundary_punctured 17).val j) = u := by
    funext j
    change ((D).radius : ℂ) * (u j / ((D).radius : ℂ)) = u j
    rw [slit_radius_eq_one slitPin, one_mul, div_one]
  rw [hu'] at hρ
  exact ⟨ρ, hiso, hle.trans_eq hρ⟩

set_option maxHeartbeats 400000 in
/-- **Link (d).** For an isometric `ρ`, `Ψ_ρ = ρ_ℂ ∘ homologyEquiv` carries the model form
`E_ℂ` to `Q_ℂ ref`, with constant `κ = 1`.
Source: `baseChange_bilin_of_isometry`, `weil_period_marking_form`. -/
theorem top_Psi_isometry (seed : wtr_Domain 4)
    (ρ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref)
    (hiso : ∀ x y, (D).variation.Q ref (ρ x) (ρ y) = seedForm seed x y) (x y : ℂ ⊗[ℤ] Λ) :
    ((D).variation.Q ref).baseChange ℂ
        (((weil_period_homologyEquiv 3 1 (by norm_num) seed).trans
          (LinearEquiv.baseChange ℚ ℂ _ _ ρ)) x)
        (((weil_period_homologyEquiv 3 1 (by norm_num) seed).trans
          (LinearEquiv.baseChange ℚ ℂ _ _ ρ)) y) =
      (weil_period_E (weil_period_diag 3 1)).baseChange ℂ x y := by
  change ((D).variation.Q ref).baseChange ℂ
      (ρ.toLinearMap.baseChange ℂ (weil_period_homologyEquiv 3 1 (by norm_num) seed x))
      (ρ.toLinearMap.baseChange ℂ (weil_period_homologyEquiv 3 1 (by norm_num) seed y)) = _
  exact (baseChange_bilin_of_isometry (seedForm seed) _ ρ.toLinearMap hiso _ _).trans
    (weil_period_marking_form 3 1 (by norm_num) seed x y)

set_option maxHeartbeats 400000 in
/-- `Ψ_ρ` commutes with complex conjugation (`b2_conj` on the model, `sigmaQ` on the fibre).
Source: `weil_period_marking_conj`, `sigmaQ_baseChange`. -/
theorem top_Psi_conj (seed : wtr_Domain 4)
    (ρ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref) (x : ℂ ⊗[ℤ] Λ) :
    HodgeBlocks.sigmaQ _ (((weil_period_homologyEquiv 3 1 (by norm_num) seed).trans
          (LinearEquiv.baseChange ℚ ℂ _ _ ρ)) x) =
      ((weil_period_homologyEquiv 3 1 (by norm_num) seed).trans
          (LinearEquiv.baseChange ℚ ℂ _ _ ρ)) (b2_conj Λ x) := by
  change HodgeBlocks.sigmaQ _
      (ρ.toLinearMap.baseChange ℂ (weil_period_homologyEquiv 3 1 (by norm_num) seed x)) =
    ρ.toLinearMap.baseChange ℂ (weil_period_homologyEquiv 3 1 (by norm_num) seed (b2_conj Λ x))
  exact (sigmaQ_baseChange ρ.toLinearMap _).trans
    (congrArg (ρ.toLinearMap.baseChange ℂ) (weil_period_marking_conj 3 1 (by norm_num) seed x).symm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **FM-0.3 at Top's binders with an isometric chart.** `top_phi_binders_scalar_member`, where
in addition (under `hpol`) the rational isomorphism `ρ` is an isometry from the seed's
polarization form to `Q ref`. The Baire step runs over the countable type of isometric `ρ`.
Source: `top_frame_le_model_isometric`, `eigenCoords_mem`, `G34TwoChart.two_chart_full_plane_scalar`,
`G34TwoChartUntwist.countable_linearEquiv`. -/
theorem top_phi_binders_scalar_isometric
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period) (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base)
    (han : AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)))
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb))
    (hperiod_compat_vhs : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb)) →
      (LinearMap.range (G34RetainedPeriodPin.frame period 1 c u).toLinearMap).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ E)
    (t₀ : Base) (ht₀ : t₀ ∈ V ∩ (germ : Set Base))
    (hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ period t₀ : Base →ₗ[ℂ] Period)) =
      Module.finrank ℂ Period) :
    ∃ ρ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref,
      (∀ x y, (D).variation.Q ref (ρ x) (ρ y) = seedForm seed x y) ∧ ∃ μ : ℂ, μ ≠ 0 ∧
      ∀ x y : Block, eigenCoords
        (((weil_period_homologyEquiv 3 1 (by norm_num) seed).trans
          (LinearEquiv.baseChange ℚ ℂ _ _ ρ)).symm
          (appendixPin.leftEmbed ((marked_root_limit_chart true).symm (x, y)))) =
        ((μ • x, μ • y), (0, 0)) := by
  classical
  let Iso : (HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref) → Prop :=
    fun ρ ↦ ∀ x y, (D).variation.Q ref (ρ x) (ρ y) = seedForm seed x y
  have hmodel : ∀ u ∈ V ∩ (germ : Set Base), ∃ ρ : {ρ // Iso ρ},
      (Matrix.toLin' (wtr_toMat 4 (period u))).graph.map
          (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) ≤
        (weil_period_F nrm (wtr_toMat 4 (period u))).map
          (ρ.1.toLinearMap.baseChange ℂ ∘ₗ
            (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) := fun u hu ↦ by
    have hbre : ∀ j, 0 < ((⟨_, hscale u hu⟩ : boundary_punctured 17).val j).re :=
      fun j ↦ slit_scaled_re_pos slitPin hu.1 j
    obtain ⟨ρ, hiso, hle⟩ := top_frame_le_model_isometric slitPin curvePin appendixPin winding
      hWinding hdual hperiod hframe_compat_scalarExtension seed mark hpol period filtration_eq u
      hu.1 (hscale u hu) (hperiod_compat_vhs u hu hbre (hperiod_compat_marking u hu hbre))
    exact ⟨⟨ρ, hiso⟩, hle⟩
  obtain ⟨ρ₀, -⟩ := hmodel t₀ ht₀
  haveI : Module.Finite ℚ (HQ (retainedSeedFibre seed).X 1) := Module.Finite.equiv ρ₀.1.symm
  haveI := G34TwoChartUntwist.countable_linearEquiv (HQ (retainedSeedFibre seed).X 1)
    ((D).variation.L.fiber ref)
  let Ψ : {ρ // Iso ρ} → (ℂ ⊗[ℤ] Λ ≃ₗ[ℂ] ℂ ⊗[ℚ] (D).variation.L.fiber ref) := fun ρ ↦
    (weil_period_homologyEquiv 3 1 (by norm_num) seed).trans (LinearEquiv.baseChange ℚ ℂ _ _ ρ.1)
  let G : {ρ // Iso ρ} → (Block × Block →ₗ[ℂ] (Block × Block) × (Block × Block)) := fun ρ ↦
    eigenCoords ∘ₗ (Ψ ρ).symm.toLinearMap ∘ₗ appendixPin.leftEmbed ∘ₗ
      (marked_root_limit_chart true).symm.toLinearMap
  let p₁ : (Block × Block) × (Block × Block) →ₗ[ℂ] Block :=
    LinearMap.fst ℂ Block Block ∘ₗ LinearMap.fst ℂ (Block × Block) (Block × Block)
  let p₂ : (Block × Block) × (Block × Block) →ₗ[ℂ] Block :=
    LinearMap.snd ℂ Block Block ∘ₗ LinearMap.fst ℂ (Block × Block) (Block × Block)
  let p₃ : (Block × Block) × (Block × Block) →ₗ[ℂ] Block :=
    LinearMap.fst ℂ Block Block ∘ₗ LinearMap.snd ℂ (Block × Block) (Block × Block)
  let p₄ : (Block × Block) × (Block × Block) →ₗ[ℂ] Block :=
    LinearMap.snd ℂ Block Block ∘ₗ LinearMap.snd ℂ (Block × Block) (Block × Block)
  let A : (Block × Block →ₗ[ℂ] Block) → Matrix (Fin 4) (Fin 4) ℂ := fun f ↦
    LinearMap.toMatrix' (f ∘ₗ LinearMap.inl ℂ Block Block)
  let B : (Block × Block →ₗ[ℂ] Block) → Matrix (Fin 4) (Fin 4) ℂ := fun f ↦
    LinearMap.toMatrix' (f ∘ₗ LinearMap.inr ℂ Block Block)
  have hG : ∀ ρ x y, G ρ (x, y) =
      ((A (p₁ ∘ₗ G ρ) *ᵥ x + B (p₁ ∘ₗ G ρ) *ᵥ y, A (p₂ ∘ₗ G ρ) *ᵥ x + B (p₂ ∘ₗ G ρ) *ᵥ y),
        (A (p₃ ∘ₗ G ρ) *ᵥ x + B (p₃ ∘ₗ G ρ) *ᵥ y, A (p₄ ∘ₗ G ρ) *ᵥ x + B (p₄ ∘ₗ G ρ) *ᵥ y)) := by
    intro ρ x y
    rw [← block_split_apply, ← block_split_apply, ← block_split_apply, ← block_split_apply]
    rfl
  have hrel : ∀ t ∈ V ∩ (germ : Set Base), ∃ ρ, ∀ x : Block,
      modelPlaneRel (periodToMat (period t))
        ((A (p₁ ∘ₗ G ρ) *ᵥ x + B (p₁ ∘ₗ G ρ) *ᵥ (periodToMat (period t) *ᵥ x),
          A (p₂ ∘ₗ G ρ) *ᵥ x + B (p₂ ∘ₗ G ρ) *ᵥ (periodToMat (period t) *ᵥ x)),
        (A (p₃ ∘ₗ G ρ) *ᵥ x + B (p₃ ∘ₗ G ρ) *ᵥ (periodToMat (period t) *ᵥ x),
          A (p₄ ∘ₗ G ρ) *ᵥ x + B (p₄ ∘ₗ G ρ) *ᵥ (periodToMat (period t) *ᵥ x))) := by
    intro t ht
    obtain ⟨ρ, hρ⟩ := hmodel t ht
    refine ⟨ρ, fun x ↦ ?_⟩
    rw [← hG]
    have hx : (x, wtr_toMat 4 (period t) *ᵥ x) ∈ (Matrix.toLin' (wtr_toMat 4 (period t))).graph := by
      rw [LinearMap.mem_graph_iff, Matrix.toLin'_apply]
    obtain ⟨w, hw, hwe⟩ := hρ (Submodule.mem_map_of_mem hx)
    have hw' : (Ψ ρ).symm (appendixPin.leftEmbed ((marked_root_limit_chart true).symm
        (x, wtr_toMat 4 (period t) *ᵥ x))) = w := by
      exact (LinearEquiv.symm_apply_eq (Ψ ρ)).2 hwe.symm
    change modelPlaneRel (wtr_toMat 4 (period t)) (eigenCoords ((Ψ ρ).symm
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm
        (x, wtr_toMat 4 (period t) *ᵥ x)))))
    rw [hw']
    exact eigenCoords_mem _ hw
  obtain ⟨ρ, hb₁, ha₂, ha₃, hb₃, ha₄, hb₄, μ, ha₁, hb₂⟩ :=
    two_chart_full_plane_scalar (by norm_num) periodToMat
      (fun ρ ↦ A (p₁ ∘ₗ G ρ)) (fun ρ ↦ B (p₁ ∘ₗ G ρ)) (fun ρ ↦ A (p₂ ∘ₗ G ρ))
      (fun ρ ↦ B (p₂ ∘ₗ G ρ)) (fun ρ ↦ A (p₃ ∘ₗ G ρ)) (fun ρ ↦ B (p₃ ∘ₗ G ρ))
      (fun ρ ↦ A (p₄ ∘ₗ G ρ)) (fun ρ ↦ B (p₄ ∘ₗ G ρ))
      period _ (slitPatch_germ_isOpen germ) han t₀ ht₀ hrank hrel
  have hfin : ∀ x y : Block, eigenCoords ((Ψ ρ).symm
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm (x, y)))) =
      ((μ • x, μ • y), (0, 0)) := by
    intro x y
    change G ρ (x, y) = _
    rw [hG]
    rw [hb₁, ha₂, ha₃, hb₃, ha₄, hb₄, ha₁, hb₂]
    simp [Matrix.smul_mulVec]
  refine ⟨ρ.1, ρ.2, μ, ?_, hfin⟩
  rintro rfl
  have hinj : Function.Injective appendixPin.leftEmbed := fun a b hab ↦
    appendixPin.leftMark.injective (Subtype.ext hab)
  have hv : ∀ x y : Block,
      appendixPin.leftEmbed ((marked_root_limit_chart true).symm (x, y)) = 0 := by
    intro x y
    have h0 := hfin x y
    simp only [zero_smul] at h0
    have h1 := eigenCoords_eq_zero h0
    exact ((LinearEquiv.symm_apply_eq (Ψ ρ)).1 h1).trans (map_zero _)
  have h1 := hinj ((hv (Pi.single 0 1) 0).trans (map_zero _).symm)
  have h2 := congrArg (marked_root_limit_chart true) h1
  rw [LinearEquiv.apply_symm_apply, map_zero, Prod.mk_eq_zero] at h2
  have h3 := congrFun h2.1 0
  simp at h3

set_option maxHeartbeats 400000 in
/-- The eigen coordinates of a vector of the `inl` part of the model's `s = -1` eigenspace.
Source: `weil_chart_eigenBasis_apply`; `Module.Basis.coord_apply`. -/
theorem eigenCoords_inl (x : Block) :
    eigenCoords (∑ i, x i • weil_period_eigen nrm (-1) (Sum.inl i)) = ((x, 0), (0, 0)) := by
  have h0 : ∀ i : Fin 4, weil_period_eigen nrm (-1) (Sum.inl i) = eigenB (0, Sum.inl i) :=
    fun i ↦ by rw [weil_chart_eigenBasis_apply]; simp
  have hrep : ∀ (i : Fin 4) (p : Fin 2 × (Fin 4 ⊕ Fin 4)),
      eigenB.repr (weil_period_eigen nrm (-1) (Sum.inl i)) p =
        if ((0 : Fin 2), (Sum.inl i : Fin 4 ⊕ Fin 4)) = p then 1 else 0 := by
    intro i p
    rw [h0, Module.Basis.repr_self, Finsupp.single_apply]
  rw [map_sum]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext j <;>
    simp [eigenCoords, Module.Basis.coord_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      hrep]

set_option maxHeartbeats 400000 in
/-- The Hermitian norm of a vector of the `inl` part of the model's `s = -1` eigenspace:
`i E_ℂ(a, conj a) = (2/√3) Σ |x_i|²`, from the model Gram.
Source: `retained_model_eigen_gram`, `b2_conj_smul`. -/
theorem model_inl_hermitian (x : Block) :
    Complex.I * (weil_period_E (weil_period_diag 3 1)).baseChange ℂ
        (∑ i, x i • weil_period_eigen nrm (-1) (Sum.inl i))
        (b2_conj Λ (∑ i, x i • weil_period_eigen nrm (-1) (Sum.inl i))) =
      (2 / (Real.sqrt 3 : ℂ)) * ∑ i, x i * (starRingEnd ℂ) (x i) := by
  have hEv : ∀ i j : Fin 4, Complex.I * (weil_period_E (weil_period_diag 3 1)).baseChange ℂ
      (weil_period_eigen nrm (-1) (Sum.inl i))
      (b2_conj Λ (weil_period_eigen nrm (-1) (Sum.inl j))) =
      if i = j then 2 / (Real.sqrt 3 : ℂ) else 0 := by
    intro i j
    rw [retained_model_eigen_gram]
    simp
  rw [map_sum (b2_conj Λ)]
  simp only [b2_conj_smul, LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have h := hEv i i
    rw [if_pos rfl] at h
    linear_combination (x i * (starRingEnd ℂ) (x i)) * h
  · intro j _ hji
    have h := hEv j i
    rw [if_neg hji] at h
    linear_combination ((starRingEnd ℂ) (x i) * x j) * h
  · intro h
    exact absurd (Finset.mem_univ i) h

#print axioms G34TwoChart.baseChange_bilin_of_isometry
#print axioms G34TwoChart.sigmaQ_baseChange
#print axioms G34TwoChart.b2_conj_smul
#print axioms seed_mark_isometry
#print axioms top_transported_eq_model_isometric
#print axioms top_frame_le_model_isometric
#print axioms top_Psi_isometry
#print axioms top_Psi_conj
#print axioms top_phi_binders_scalar_isometric
#print axioms eigenCoords_inl
#print axioms model_inl_hermitian

end G34TwoChartTop

end HodgeLean.Foundations.Program.G34Native
