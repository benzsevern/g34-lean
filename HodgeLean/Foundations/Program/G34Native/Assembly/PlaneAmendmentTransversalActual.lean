module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneAmendmentJointWitness
import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryLocalPeriodAndEigenTransport
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryMarkedEndomorphisms
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCommutingLogs
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualMonodromy
import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriods
import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberHodgeDimensions
import HodgeLean.Foundations.Program.LimitMixedHodgeTop2

/-! # The AFTER `hperiod_compat_vhs` plane misses `Block₁` at Top's constants (exploratory)

The amended `hperiod_compat_vhs` asks, at each `u`, for a matrix `limitPeriod u` whose paper-chart plane `{(Y y, y)}`,
untwisted and carried by `L ∘ chart⁻¹`, is the untwisted VHS plane `boundary_untwisted … ⊓ E`. A paper-chart plane is
exactly a plane that meets the first block `Block₁ = inl` only in `0`. This file checks that half of the existence at
Top's own constants, from Top's model-side binders only (the frame binders `hWinding`, `hdual`, `hperiod`,
`hframe_compat_scalarExtension`, and `hpol`, `mapsTo`, `filtration_eq`; no amended conjunct and no BEFORE
`hperiod_compat_vhs`): `amended_vhs_misses_block₁`. The route is the pair of facts behind
`G34PlaneAmendmentJointWitness.phi_frame_model_clash`, used the other way round: `L(Block₁)` is isotropic for the
Hermitian form (`top_frame_block_isotropic`'s route, with `X_0` invertible), and the transported Hodge plane is definite
(`hpol` with the Riemann relations of `weil_period_F` on `wtr_Domain 4`). An isotropic vector of a definite plane is
`0`, so the untwisted VHS plane misses `L(Block₁)`. The dimension half (`amended_vhs_dim`: the comap has rank four at
every positive-slit point) uses only the field `flat_quadratic_action` of Top's binder `slitPin`, through
`untwisted_inf_eigenspace_finrank_of_flat` (the route of the private `markedUntwisted_slitDimensions`). Together they
give the amended conjunct with one function `limitPeriod` (`amended_vhs_conjunct`), in the stronger form without its
`hperiod_compat_marking` antecedent. Nothing imports this file; `Top`, `TopSplit`, `PeriodMap` and every signature are
unchanged. Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

open MarkedReferencePrymEndpoint (boundaryAnchor index marked_reference_prym_based_match)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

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
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

namespace G34PlaneTransversalActual

open G34TwoChart G34TwoChartTop

set_option maxHeartbeats 400000 in
/-- The printed logarithm `M_0` in block form: `(0, 6 · X_0; 0, 0)` over `ℂ`.
Source: `g34b_Mlog`, `g34b_N`. -/
theorem mlog_zero_blocks :
    M(0) = Matrix.fromBlocks 0 (((markedRootPlumbingCenterOrder : ℕ) : ℂ) •
      (g34b_X 0).map hp_embed) 0 0 := by
  ext i j
  cases i <;> cases j <;> simp [g34b_Mlog, g34b_N, Matrix.fromBlocks]

set_option maxHeartbeats 400000 in
/-- `M_0` maps onto the first block: every `(v, 0)` is `M_0 z` (`X_0` is invertible, with the
explicit inverse `g34b_X₀inv`).
Source: `g34b_X₀_mul_inv_aux`, `mlog_zero_blocks`. -/
theorem exists_mlog_zero_preimage (v : Block) :
    ∃ z : Ambient, Matrix.toLin' M(0) z = Sum.elim v 0 := by
  have hc : ((markedRootPlumbingCenterOrder : ℕ) : ℂ) ≠ 0 := by
    simp [markedRootPlumbingCenterOrder]
  have hX : (g34b_X 0).map hp_embed * g34b_X₀inv.map hp_embed = 1 := by
    rw [← Matrix.map_mul, g34b_X₀_mul_inv_aux, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨Sum.elim 0 (((markedRootPlumbingCenterOrder : ℕ) : ℂ)⁻¹ •
    (g34b_X₀inv.map hp_embed *ᵥ v)), ?_⟩
  rw [Matrix.toLin'_apply, mlog_zero_blocks, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, add_zero,
    Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mul,
    Matrix.zero_mul, hX, Matrix.one_mulVec, smul_zero, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Eigenspace intersections are carried by an intertwining equivalence.
Source: copy of the private `mapInfEigenspace` in `MarkedRootLimitProjectorsProofs`. -/
theorem map_inf_eigenspace_of_intertwine
    {H₁ K₁ : Type*} [AddCommGroup H₁] [Module ℂ H₁] [AddCommGroup K₁] [Module ℂ K₁]
    (e : H₁ ≃ₗ[ℂ] K₁) (A : Module.End ℂ H₁) (B : Module.End ℂ K₁)
    (he : ∀ x, e (A x) = B (e x)) (F : Submodule ℂ H₁) (a : ℂ) :
    (F ⊓ Module.End.eigenspace A a).map e.toLinearMap =
      F.map e.toLinearMap ⊓ Module.End.eigenspace B a := by
  rw [Submodule.map_inf _ e.injective]
  congr 1
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change B (e x) = a • e x
    exact (he x).symm.trans
      ((congrArg e (Module.End.mem_eigenspace_iff.mp hx)).trans (map_smul e a x))
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    refine ⟨x, Module.End.mem_eigenspace_iff.mpr (e.injective ?_), rfl⟩
    rw [he, map_smul]
    exact Module.End.mem_eigenspace_iff.mp hy

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Pointwise dimension count: for integral data with a flat rational action that the
comparison carries to the quadratic action of the printed fibre, the untwisted plane at any
positive-slit point of the cover meets the `root` eigenspace of the diagonal operator in rank
four.
Source: `boundary_untwisted_inf_eigenspace_of_flat`, `boundary_marking_flatEnd_complex`,
`MarkedDiagonalIntegralDataOf.compare_filtration` and `weil_member_hodge_dimensions` (the
route of the private `markedUntwisted_slitDimensions` and `markedSlit_ranks`). -/
theorem untwisted_inf_eigenspace_finrank_of_flat
    {U : TopologicalSpace.Opens Base} {select : marked_smoothing_domain U → PrintedCoverIndex}
    (data : MarkedDiagonalIntegralData U select)
    (A : ∀ b, Module.End ℚ (data.variation.L.fiber b))
    (hflat : ∀ {b d} (p : Path.Homotopic.Quotient b d) x,
      data.variation.L.transport p (A b x) = A d (data.variation.L.transport p x))
    (hmark : ∀ b hb x, data.compare b hb (A b x) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
        (select ⟨_, data.chart_mem b hb⟩)).W.J (data.compare b hb x))
    (ζ : Fin 17 → ℍ) (hζ : ∀ j, 0 < ((boundary_cover 17 ζ).val j).re) :
    Module.finrank ℂ ↥(boundary_untwisted data.variation (fun _ ↦ data.reference) ζ 1 ⊓
      Module.End.eigenspace (marked_diagonal_operator data) root) = 4 := by
  classical
  let z₀ : Fin 17 → ℍ := fun _ ↦ data.reference
  let q := boundary_cover 17
  let b₀ := q z₀
  let b := q ζ
  letI := boundary_simplyConnected_pi (fun _ : Fin 17 ↦ ℍ)
  have hslit (d : boundary_punctured 17) (hd : ∀ j, 0 < (d.val j).re) :
      A d = marked_slit_rational_operator data d hd := by
    apply LinearMap.ext
    intro x
    apply (data.compare d hd).injective
    unfold marked_slit_rational_operator
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact hmark d hd x
  have hA : (A b₀).baseChange ℂ = marked_diagonal_operator data := by
    rw [hslit b₀ data.reference_pos]
    exact marked_slit_rational_operator_reference data
  rw [← hA]
  let N := ∑ j, (ζ j : ℂ) •
    (e1_monodromyLog (boundary_monodromy data.variation z₀ j).toLinearMap).baseChange ℂ
  have hnil : IsNilpotent N := by
    apply Commute.isNilpotent_sum
    · intro j _
      exact ((e1_monodromyLog_isNilpotent
        (boundary_monodromy data.variation z₀ j).toLinearMap).map
          (Module.End.baseChangeHom ℚ ℂ _)).smul (ζ j : ℂ)
    · intro i j _ _
      have commLog {X Y : Module.End ℚ (data.variation.L.fiber b₀)} (h : Commute X Y) :
          Commute X (e1_monodromyLog Y) := by
        unfold e1_monodromyLog
        split
        · exact (boundary_commute_log_right (h.pow_right _)).smul_right _
        · exact Commute.zero_right _
      have hc := (commLog (commLog
        (boundary_actual_monodromy_commute data.variation z₀ i j)).symm).symm
      exact ((hc.map (Module.End.baseChangeHom ℚ ℂ _)).smul_left (ζ i : ℂ)).smul_right (ζ j : ℂ)
  have hExp : Function.Injective (e1_expNil N) :=
    ((Module.End.isUnit_iff _).mp (LimitMixedHodgeTop2.expNil_isUnit hnil)).injective
  let e := LinearEquiv.baseChange ℚ ℂ _ _ (boundary_coverMarking data.variation.L q z₀ ζ)
  rw [boundary_untwisted_inf_eigenspace_of_flat data.variation A hflat 1 z₀ ζ root,
    LimitMixedHodgeTop2.finrank_map_of_injective (e1_expNil N) hExp]
  change Module.finrank ℂ ↥((data.variation.F 1 b).map e.toLinearMap ⊓ _) = _
  rw [← map_inf_eigenspace_of_intertwine e _ _
      (boundary_marking_flatEnd_complex data.variation.L q A hflat z₀ ζ),
    e.finrank_map_eq]
  let t : marked_smoothing_domain U := ⟨_, data.chart_mem b hζ⟩
  let family := markedPrintedGeometricPrymFamily.toPrymFamily
  let P := family.fiber (select t)
  let cmp := LinearEquiv.baseChange ℚ ℂ _ _ (data.compare b hζ)
  have hcmp (x) : cmp ((A b).baseChange ℂ x) = P.W.Jc (cmp x) := by
    rw [hslit b hζ]
    unfold marked_slit_rational_operator
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]
    change cmp (cmp.symm (P.W.Jc (cmp x))) = _
    exact cmp.apply_symm_apply _
  have hF : (data.variation.F 1 b).map cmp.toLinearMap = b60c_F P :=
    data.compare_filtration b hζ
  rw [← cmp.finrank_map_eq, map_inf_eigenspace_of_intertwine cmp _ P.W.Jc hcmp, hF, inf_comm]
  have hroot : root = HodgeBlocks.WeilAction.omegaC 3 := by
    simp [hp_embed, HodgeBlocks.WeilAction.omegaC]
  rw [hroot]
  exact (weil_member_hodge_dimensions P (g34h_fiber_polarized family (select t))).2.1

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The untwisted VHS plane misses `L(Block₁)`, at Top's constants.** From Top's frame binders
(`hWinding`, `hdual`, `hperiod`, `hframe_compat_scalarExtension`) and model binders `hpol`,
`mapsTo`, `filtration_eq` (Top's texts, `PeriodMap.lean:1094-1115`), at every `u ∈ SlitPatch` (with
`hb`): if `L chart⁻¹ (printedUntwist u (v, 0))` lies in the untwisted plane
`boundary_untwisted … (principalLift (u / r)) 1 ⊓ E` (the right side of the AFTER
`hperiod_compat_vhs`), then `v = 0`. Route: `printedUntwist` fixes `(v, 0)`, so
`w = L chart⁻¹ (v, 0)` is fixed by the untwist and lies in the lifted plane, which is
`Ψ_ρ (weil_period_F (period u))` for an isometric rational `ρ`
(`top_transported_eq_model_isometric`, from `hpol` and `filtration_eq`). `w = L (M_0 z)` for some
`z` (`X_0` invertible) is `(T_0 − 1)_ℂ (−L z)`, so `Q_ℂ (w, conj w) = 0`
(`top_monodromy_image_isotropic`). Through `Ψ_ρ` this is `i E(a, conj a) = 0` for `a` in
`weil_period_F (period u)`, and the Riemann relations on `wtr_Domain 4` (`mapsTo`) force `a = 0`.
Source: G34 v1.5, §8.2 (l.501: `F¹₀ ∩ I_ℂ = 0`; l.509), checked against source; `top_frame_comp_eq`,
`top_untwist_injective`, `top_transported_eq_model_isometric`, `top_monodromy_image_isotropic`,
`top_Psi_isometry`, `top_Psi_conj`, `weil_period_riemann`. -/
theorem amended_vhs_misses_block₁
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
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (u : Base) (hu : u ∈ V)
    (hb : (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (v : Block)
    (hv : appendixPin.leftEmbed ((marked_root_limit_chart true).symm
        (MarkedFullSlitMarking.printedUntwist 1 c u (v, 0))) ∈
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E) :
    v = 0 := by
  classical
  let L' : Ambient →ₗ[ℂ] ℂ ⊗[ℚ] (D).variation.L.fiber ref := appendixPin.leftEmbed
  have hU := G34TwoChartTopChecks.printedUntwist_inl 1 c u v
  rw [hU] at hv
  -- the untwist fixes `w = L chart⁻¹ (v, 0)`, so `w` lies in the lifted plane
  have hfix := top_frame_comp_eq slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension u hb (v, 0)
  rw [hU] at hfix
  have hinjX := top_untwist_injective slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension (fun j ↦ ((boundary_principalLift ⟨_, hb⟩ j : ℍ) : ℂ))
  have hv1 := hv.1
  obtain ⟨w', hw', hwX⟩ := Submodule.mem_map.1 hv1
  have hww : w' = L' ((marked_root_limit_chart true).symm (v, 0)) := hinjX (hwX.trans hfix)
  rw [hww] at hw'
  -- the lifted plane is the model plane of `period u` under an isometric `Ψ_ρ`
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
  have hmodel := (le_of_eq hρ) hw'
  obtain ⟨a, ha, haw⟩ := Submodule.mem_map.1 hmodel
  have hwa : L' ((marked_root_limit_chart true).symm (v, 0)) =
      ((weil_period_homologyEquiv 3 1 (by norm_num) seed).trans
        (LinearEquiv.baseChange ℚ ℂ _ _ ρ)) a := haw.symm
  -- `w = L (M_0 z)` is isotropic for the Hermitian form
  obtain ⟨z, hz⟩ := exists_mlog_zero_preimage v
  have hchart : (marked_root_limit_chart true).symm (v, 0) = Matrix.toLin' M(0) z := by
    rw [hz]
    funext k
    cases k <;> rfl
  have hRational := g34_phi_reference_rational_return slitPin curvePin appendixPin winding
    hWinding hdual hperiod
  have hL : L' (Matrix.toLin' M(0) z) = (T(0) - 1).baseChange ℂ (-(L' z)) := by
    have h : (T(0)).baseChange ℂ (L' z) = L' (z - Matrix.toLin' M(0) z) :=
      LinearMap.congr_fun (hframe_compat_scalarExtension 0 (hRational 0)) z
    have hsub : (T(0) - 1).baseChange ℂ (-(L' z)) = (T(0)).baseChange ℂ (-(L' z)) - -(L' z) := by
      rw [LinearMap.baseChange_sub, LinearMap.baseChange_one]
      rfl
    rw [hsub, map_neg, h, map_sub]
    abel
  have hconj : HodgeBlocks.sigmaQ ((D).variation.L.fiber ref) (L' (Matrix.toLin' M(0) z)) =
      (T(0) - 1).baseChange ℂ (HodgeBlocks.sigmaQ ((D).variation.L.fiber ref) (-(L' z))) := by
    rw [hL]
    exact sigmaQ_baseChange _ _
  have hiso0 : ((D).variation.Q ref).baseChange ℂ (L' (Matrix.toLin' M(0) z))
      (HodgeBlocks.sigmaQ ((D).variation.L.fiber ref) (L' (Matrix.toLin' M(0) z))) = 0 := by
    rw [hconj, hL]
    exact top_monodromy_image_isotropic slitPin curvePin appendixPin winding hWinding hdual
      hperiod hframe_compat_scalarExtension 0 _ _
  rw [← hchart, hwa, top_Psi_conj, top_Psi_isometry slitPin seed ρ hiso] at hiso0
  -- the Riemann relations on `wtr_Domain 4` make `a = 0`
  have hR := weil_period_riemann (n := 4) (weil_period_diag 3 1) (weil_period_normalization 3 1)
    (weil_period_normalization_sign 3 1 (by norm_num)) ⟨period u, mapsTo hu⟩
  have ha0 : a = 0 := by
    by_contra hne
    have hpos := hR.positive a ha hne
    rw [hiso0, mul_zero, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  rw [ha0, map_zero] at hwa
  have hinj : Function.Injective appendixPin.leftEmbed := by
    intro x y hxy
    exact appendixPin.leftMark.injective (Subtype.ext hxy)
  have h0 : (marked_root_limit_chart true).symm (v, 0) = 0 :=
    hinj (hwa.trans (map_zero _).symm)
  have h1 := congrArg (marked_root_limit_chart true) h0
  rw [LinearEquiv.apply_symm_apply, map_zero, Prod.mk_eq_zero] at h1
  exact h1.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The same, as a statement about the pulled-back plane: under Top's frame and model binders,
the preimage of the untwisted VHS plane under `L ∘ chart⁻¹ ∘ printedUntwist u` is disjoint from
the first block. This is the transversality half of the existence of `limitPeriod u` in the AFTER
`hperiod_compat_vhs` (a plane of `Block × Block` disjoint from `inl` and of dimension `4` is a
paper-chart plane, `paperGraph_disjoint_inl` / `exists_paperGraph_of_disjoint`).
Source: `amended_vhs_misses_block₁`. -/
theorem amended_vhs_comap_disjoint_inl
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
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (u : Base) (hu : u ∈ V)
    (hb : (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17) :
    Disjoint
      (Submodule.comap
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u)
        (boundary_untwisted (D).variation (fun _ ↦ (D).reference)
          (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E))
      (LinearMap.range (LinearMap.inl ℂ Block Block)) := by
  rw [Submodule.disjoint_def]
  rintro x hx ⟨v, rfl⟩
  have hv0 : v = 0 := amended_vhs_misses_block₁ slitPin curvePin appendixPin winding hWinding
    hdual hperiod hframe_compat_scalarExtension seed mark hpol period mapsTo filtration_eq u hu hb v
    hx
  rw [hv0, LinearMap.inl_apply]
  rfl

set_option maxHeartbeats 400000 in
/-- The printed untwist is bijective (it is the shear `(a, b) ↦ (a − K b, b)`).
Source: `G34TwoChartTopChecks.printedUntwist_inl`, `.printedUntwist_inr_snd`. -/
theorem printedUntwist_surjective (u : Base) :
    Function.Surjective (MarkedFullSlitMarking.printedUntwist 1 c u) := by
  refine LinearMap.injective_iff_surjective.1 ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨a, b⟩ hk
  rw [LinearMap.mem_ker] at hk
  have hsplit : ((a, b) : Block × Block) = (a, 0) + (0, b) := by simp
  rw [hsplit, map_add, G34TwoChartTopChecks.printedUntwist_inl] at hk
  have hb : b = 0 := by
    have h2 := congrArg Prod.snd hk
    simpa [G34TwoChartTopChecks.printedUntwist_inr_snd] using h2
  subst hb
  have h1 : (MarkedFullSlitMarking.printedUntwist 1 c u) (0, 0) = 0 := map_zero _
  rw [h1, add_zero] at hk
  rw [hk]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The AFTER `hperiod_compat_vhs` at one point, up to a dimension count.** Under Top's frame
and model binders, at `u ∈ SlitPatch` (with `hb`): if the pulled-back untwisted VHS plane has
dimension `4` (the input `hdim`, TeX l.501's `dim F¹ = n` at `u`; not derived here), then some
`Y : Period` satisfies the conclusion of the AFTER `hperiod_compat_vhs` at `u`, Top's text:
`((paperPlane Y).map (printedUntwist 1 c u)).map (L ∘ chart⁻¹) = boundary_untwisted … ⊓ E`.
So `limitPeriod u := Y` meets §2.2 pointwise; the transversality half is
`amended_vhs_comap_disjoint_inl`.
Source: `amended_vhs_comap_disjoint_inl`, `G34PlaneAmendmentJointWitness.exists_paperGraph_of_disjoint`,
`G34TwoChartTop.periodToMat`. -/
theorem amended_vhs_limitPeriod_exists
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
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (u : Base) (hu : u ∈ V)
    (hb : (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hdim : Module.finrank ℂ (Submodule.comap
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u)
        (boundary_untwisted (D).variation (fun _ ↦ (D).reference)
          (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E)) = 4) :
    ∃ Y : Period,
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 Y)).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E := by
  classical
  have hdisj := amended_vhs_comap_disjoint_inl slitPin curvePin appendixPin winding hWinding hdual
    hperiod hframe_compat_scalarExtension seed mark hpol period mapsTo filtration_eq u hu hb
  obtain ⟨T, hT⟩ := G34PlaneAmendmentJointWitness.exists_paperGraph_of_disjoint _ hdisj
    (hdim.trans (Module.finrank_fin_fun ℂ).symm)
  refine ⟨G34TwoChartTop.periodToMat.symm (LinearMap.toMatrix' T), ?_⟩
  have hY : Matrix.toLin' (wtr_toMat 4 (G34TwoChartTop.periodToMat.symm (LinearMap.toMatrix' T))) =
      T := by
    rw [← G34TwoChartTop.periodToMat_apply, LinearEquiv.apply_symm_apply, Matrix.toLin'_toMatrix']
  rw [hY]
  have hPG : LinearMap.range (T.prod LinearMap.id) = Submodule.comap
      (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
        MarkedFullSlitMarking.printedUntwist 1 c u)
      (boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E) := hT.symm
  rw [hPG, ← Submodule.map_comp, LinearMap.comp_assoc, Submodule.map_comap_eq]
  refine inf_eq_right.2 (inf_le_right.trans fun x hx ↦ ?_)
  obtain ⟨y, hy⟩ := printedUntwist_surjective u
    (marked_root_limit_chart true (appendixPin.leftMark.symm ⟨x, hx⟩))
  refine ⟨y, ?_⟩
  change appendixPin.leftEmbed ((marked_root_limit_chart true).symm
    (MarkedFullSlitMarking.printedUntwist 1 c u y)) = x
  rw [hy, LinearEquiv.symm_apply_apply]
  change ((appendixPin.leftMark (appendixPin.leftMark.symm ⟨x, hx⟩) : _)) = x
  rw [LinearEquiv.apply_symm_apply]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The dimension count of the amended `hperiod_compat_vhs` at Top's constants, at every
positive-slit point: the comap of `boundary_untwisted … ⊓ E` along `L ∘ chart⁻¹ ∘ untwist` has
rank four. The only input is the field `flat_quadratic_action` of Top's binder `slitPin`.
Source: `untwisted_inf_eigenspace_finrank_of_flat`, `G34SlitComparisonPin.flat_quadratic_action`,
`boundary_cover_principalLift`. -/
theorem amended_vhs_dim
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin) (u : Base)
    (hb : (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hpos : ∀ j, 0 < ((⟨_, hb⟩ : boundary_punctured 17).val j).re) :
    Module.finrank ℂ (Submodule.comap
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u)
        (boundary_untwisted (D).variation (fun _ ↦ (D).reference)
          (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E)) = 4 := by
  classical
  obtain ⟨A, hflat, hmark⟩ := slitPin.flat_quadratic_action
  have hζ : ∀ j, 0 < ((boundary_cover 17 (boundary_principalLift ⟨_, hb⟩)).val j).re := by
    rw [boundary_cover_principalLift]
    exact hpos
  have hX := untwisted_inf_eigenspace_finrank_of_flat (D) A hflat hmark _ hζ
  have hinj : Function.Injective (appendixPin.leftEmbed ∘ₗ
      (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
        MarkedFullSlitMarking.printedUntwist 1 c u) :=
    (Subtype.val_injective.comp appendixPin.leftMark.injective).comp
      ((marked_root_limit_chart true).symm.injective.comp
        (LinearMap.injective_iff_surjective.2 (printedUntwist_surjective u)))
  have hle : E ≤ LinearMap.range (appendixPin.leftEmbed ∘ₗ
      (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
        MarkedFullSlitMarking.printedUntwist 1 c u) := by
    intro x hx
    obtain ⟨y, hy⟩ := printedUntwist_surjective u
      (marked_root_limit_chart true (appendixPin.leftMark.symm ⟨x, hx⟩))
    refine ⟨y, ?_⟩
    change appendixPin.leftEmbed ((marked_root_limit_chart true).symm
      (MarkedFullSlitMarking.printedUntwist 1 c u y)) = x
    rw [hy, LinearEquiv.symm_apply_apply]
    change ((appendixPin.leftMark (appendixPin.leftMark.symm ⟨x, hx⟩) : _)) = x
    rw [LinearEquiv.apply_symm_apply]
  have he := (Submodule.equivMapOfInjective _ hinj (Submodule.comap
      (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
        MarkedFullSlitMarking.printedUntwist 1 c u)
      (boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E))).finrank_eq
  rw [Submodule.map_comap_eq] at he
  refine he.trans ?_
  rw [inf_eq_right.2 ?_]
  · exact hX
  · exact inf_le_right.trans hle

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The pointwise `limitPeriod` of the amended `hperiod_compat_vhs` at Top's constants, at every
positive-slit point, from Top's model-side binders only (no amended conjunct, no BEFORE
`hperiod_compat_vhs`, no dimension hypothesis).
Source: `amended_vhs_limitPeriod_exists`, `amended_vhs_dim`. -/
theorem amended_vhs_limitPeriod_exists_slit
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
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (u : Base) (hu : u ∈ V)
    (hb : (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hpos : ∀ j, 0 < ((⟨_, hb⟩ : boundary_punctured 17).val j).re) :
    ∃ Y : Period,
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 Y)).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E :=
  amended_vhs_limitPeriod_exists slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension seed mark hpol period mapsTo filtration_eq u hu hb
    (amended_vhs_dim slitPin curvePin appendixPin u hb hpos)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The amended `hperiod_compat_vhs` conjunct (§2.2) at Top's constants, in the stronger form
without its `hperiod_compat_marking` antecedent: given Top's model-side binders and Top's `germ`
and `hscale`, one function `limitPeriod` satisfies the AFTER plane equation at every
positive-slit point of `V ∩ germ`.
Source: `amended_vhs_limitPeriod_exists_slit`. -/
theorem amended_vhs_conjunct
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
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17) :
    ∃ limitPeriod : Base → Period, ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      ∀ (_ : ∀ j, 0 < ((⟨_, hscale u hu⟩ : boundary_punctured 17).val j).re),
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ E := by
  classical
  have hex (u : Base) (h : ∃ hu : u ∈ V ∩ (germ : Set Base),
      ∀ j, 0 < ((⟨_, hscale u hu⟩ : boundary_punctured 17).val j).re) :=
    amended_vhs_limitPeriod_exists_slit slitPin curvePin appendixPin winding hWinding hdual
      hperiod hframe_compat_scalarExtension seed mark hpol period mapsTo filtration_eq u
      h.1.1 (hscale u h.1) h.2
  refine ⟨fun u ↦ if h : ∃ hu : u ∈ V ∩ (germ : Set Base),
      ∀ j, 0 < ((⟨_, hscale u hu⟩ : boundary_punctured 17).val j).re
    then (hex u h).choose else 0, fun u hu hpos ↦ ?_⟩
  have h : ∃ hu : u ∈ V ∩ (germ : Set Base),
      ∀ j, 0 < ((⟨_, hscale u hu⟩ : boundary_punctured 17).val j).re := ⟨hu, hpos⟩
  simp only [dif_pos h]
  exact (hex u h).choose_spec

/-- Falsifier for the route: the first block is not transversal to itself, so the conclusion
`v = 0` is not automatic: `(e₀, 0)` lies in `range inl` and is nonzero.
Source: `LinearMap.inl`. -/
theorem inl_range_nontrivial :
    ((Pi.single 0 1 : Block), (0 : Block)) ∈ LinearMap.range (LinearMap.inl ℂ Block Block) ∧
      ((Pi.single 0 1 : Block), (0 : Block)) ≠ 0 := by
  refine ⟨⟨Pi.single 0 1, rfl⟩, fun h ↦ ?_⟩
  have := congrFun (congrArg Prod.fst h) 0
  simp at this

#print axioms mlog_zero_blocks
#print axioms exists_mlog_zero_preimage
#print axioms untwisted_inf_eigenspace_finrank_of_flat
#print axioms amended_vhs_dim
#print axioms amended_vhs_limitPeriod_exists_slit
#print axioms amended_vhs_conjunct
#print axioms amended_vhs_misses_block₁
#print axioms amended_vhs_comap_disjoint_inl
#print axioms printedUntwist_surjective
#print axioms amended_vhs_limitPeriod_exists
#print axioms inl_range_nontrivial

end G34PlaneTransversalActual

end HodgeLean.Foundations.Program.G34Native
